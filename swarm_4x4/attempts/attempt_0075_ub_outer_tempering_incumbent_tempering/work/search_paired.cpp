#include <map>
#include <bit>
// Wave 3 Lane ub_relay_sa: Dynamic-Copy Physical-IR Simulated Annealer
// Supports variable-length COPY insertion (live-range split, 2-hop compaction, t=0 openings),
// COPY deletion (live-range coalesce with conflict-write eviction), 2-arg/3-arg ADD retargeting,
// exact SSA Kempe-chain swaps, dependency-safe topological shifts, 15-tree associative rotations,
// contraction swaps, and built-in exact Z[x_0..x_31] bilinear verifier.
//
// Compile: g++ -O3 -march=native -std=c++20 -pthread work/relay_sa.cpp -o work/relay_sa

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <thread>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace fs = std::filesystem;

static constexpr int MAX_ADDR = 60;          // 1..60 fits safely inside uint64_t (1ULL << a)
static constexpr int MAX_OPS = 160;          // stack-allocated op buffer
static constexpr int MAX_VALS = 32 + MAX_OPS;
static constexpr int MAX_TAGS = 288;         // 0=empty, 1..32=inputs, 32+(c<<4)+mask = subsums
static constexpr int MIN_COPIES = 0;
static constexpr int MAX_COPIES = 48;
static constexpr int INF_COST = 1000000000;

constexpr uint8_t calc_addr_cost(int a) {
    if (a <= 0) return 0;
    int r = 1;
    while (r * r < a) ++r;
    return static_cast<uint8_t>(r);
}

static constexpr std::array<uint8_t, 64> make_cost_table() {
    std::array<uint8_t, 64> t{};
    for (int a = 0; a < 64; ++a) t[a] = calc_addr_cost(a);
    return t;
}
static constexpr auto ADDR_COST = make_cost_table();

static inline constexpr uint16_t tag_input(int u) {
    return static_cast<uint16_t>(1 + u);
}
static inline constexpr uint16_t tag_subsum(int c, int mask) {
    return static_cast<uint16_t>(32 + (c << 4) + mask);
}
static inline constexpr bool is_input_tag(uint16_t t) {
    return t >= 1 && t <= 32;
}
static inline constexpr bool is_subsum_tag(uint16_t t) {
    return t >= 33 && t < 288;
}
static inline constexpr int subsum_cell(uint16_t t) {
    return (t - 32) >> 4;
}
static inline constexpr int subsum_mask(uint16_t t) {
    return (t - 32) & 15;
}

enum OpKind : uint8_t {
    OP_MUL = 0,
    OP_ADD = 1,
    OP_COPY = 2
};

struct PhysOp {
    uint8_t kind;
    uint8_t dst;
    uint8_t s1;
    uint8_t s2; // 0 for OP_COPY
};

struct ConcreteProg {
    uint8_t in_addr[32];
    int n_ops;
    PhysOp ops[MAX_OPS];
    uint8_t out_addr[16];
};

struct Rng {
    uint64_t s;
    explicit Rng(uint64_t seed = 1) : s(seed ? seed : 0x9e3779b97f4a7c15ULL) {}
    inline uint64_t next_u64() {
        uint64_t z = (s += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
    inline uint32_t bounded(uint32_t bound) {
        return bound ? static_cast<uint32_t>((static_cast<__uint128_t>(next_u64()) * bound) >> 64) : 0;
    }
    inline int range(int lo, int hi_inclusive) {
        if (hi_inclusive <= lo) return lo;
        return lo + static_cast<int>(bounded(static_cast<uint32_t>(hi_inclusive - lo + 1)));
    }
    inline double uniform01() {
        return (next_u64() >> 11) * (1.0 / 9007199254740992.0);
    }
};

struct TreeStep {
    uint8_t a, b;
};
struct TreeSpec {
    TreeStep steps[3];
};

static constexpr TreeSpec TREES_15[15] = {
    {{{0, 1}, {2, 3}, {4, 5}}}, // 0: (0+1) + (2+3)
    {{{0, 2}, {1, 3}, {4, 5}}}, // 1: (0+2) + (1+3)
    {{{0, 3}, {1, 2}, {4, 5}}}, // 2: (0+3) + (1+2)
    {{{0, 1}, {4, 2}, {5, 3}}}, // 3: (((0+1)+2)+3)
    {{{0, 1}, {4, 3}, {5, 2}}}, // 4: (((0+1)+3)+2)
    {{{0, 2}, {4, 1}, {5, 3}}}, // 5: (((0+2)+1)+3)
    {{{0, 2}, {4, 3}, {5, 1}}}, // 6: (((0+2)+3)+1)
    {{{0, 3}, {4, 1}, {5, 2}}}, // 7: (((0+3)+1)+2)
    {{{0, 3}, {4, 2}, {5, 1}}}, // 8: (((0+3)+2)+1)
    {{{1, 2}, {4, 0}, {5, 3}}}, // 9: (((1+2)+0)+3)
    {{{1, 2}, {4, 3}, {5, 0}}}, // 10: (((1+2)+3)+0)
    {{{1, 3}, {4, 0}, {5, 2}}}, // 11: (((1+3)+0)+2)
    {{{1, 3}, {4, 2}, {5, 0}}}, // 12: (((1+3)+2)+0)
    {{{2, 3}, {4, 0}, {5, 1}}}, // 13: (((2+3)+0)+1)
    {{{2, 3}, {4, 1}, {5, 0}}}, // 14: (((2+3)+1)+0)
};

// ============================================================================
// Fast O(N) Exact Classical Verifier & Cost Evaluator (~100ns, stack-only)
// ============================================================================
inline int eval_and_verify_classical(const ConcreteProg& p) {
    if (p.n_ops < 64 || p.n_ops > MAX_OPS) return INF_COST;

    uint16_t mem_tag[64];
    std::memset(mem_tag, 0, sizeof(mem_tag));

    uint64_t in_mask = 0;
    for (int u = 0; u < 32; ++u) {
        uint8_t a = p.in_addr[u];
        if (a < 1 || a > MAX_ADDR) return INF_COST;
        uint64_t bit = (1ULL << a);
        if (in_mask & bit) return INF_COST;
        in_mask |= bit;
        mem_tag[a] = tag_input(u);
    }

    uint64_t written_mask = 0;
    int cost = 0;
    const int n = p.n_ops;

    for (int i = 0; i < n; ++i) {
        const PhysOp& op = p.ops[i];
        if (op.dst < 1 || op.dst > MAX_ADDR || op.s1 < 1 || op.s1 > MAX_ADDR) return INF_COST;
        if (op.kind == OP_COPY) {
            uint16_t t1 = mem_tag[op.s1];
            if (!t1) return INF_COST;
            cost += ADDR_COST[op.s1];
            mem_tag[op.dst] = t1;
            written_mask |= (1ULL << op.dst);
        } else if (op.kind == OP_MUL) {
            if (op.s2 < 1 || op.s2 > MAX_ADDR) return INF_COST;
            uint16_t t1 = mem_tag[op.s1];
            uint16_t t2 = mem_tag[op.s2];
            if (!is_input_tag(t1) || !is_input_tag(t2)) return INF_COST;
            int u1 = t1 - 1, u2 = t2 - 1;
            int r, k, j;
            if (u1 < 16 && u2 >= 16) {
                r = u1 >> 2;
                k = u1 & 3;
                if (((u2 - 16) >> 2) != k) return INF_COST;
                j = (u2 - 16) & 3;
            } else if (u2 < 16 && u1 >= 16) {
                r = u2 >> 2;
                k = u2 & 3;
                if (((u1 - 16) >> 2) != k) return INF_COST;
                j = (u1 - 16) & 3;
            } else {
                return INF_COST;
            }
            cost += ADDR_COST[op.s1] + ADDR_COST[op.s2];
            mem_tag[op.dst] = tag_subsum((r << 2) | j, 1 << k);
            written_mask |= (1ULL << op.dst);
        } else if (op.kind == OP_ADD) {
            if (op.s2 < 1 || op.s2 > MAX_ADDR) return INF_COST;
            uint16_t t1 = mem_tag[op.s1];
            uint16_t t2 = mem_tag[op.s2];
            if (!is_subsum_tag(t1) || !is_subsum_tag(t2)) return INF_COST;
            int c1 = subsum_cell(t1), m1 = subsum_mask(t1);
            int c2 = subsum_cell(t2), m2 = subsum_mask(t2);
            if (c1 != c2 || (m1 & m2) != 0) return INF_COST;
            cost += ADDR_COST[op.s1] + ADDR_COST[op.s2];
            mem_tag[op.dst] = tag_subsum(c1, m1 | m2);
            written_mask |= (1ULL << op.dst);
        } else {
            return INF_COST;
        }
    }

    uint64_t out_mask = 0;
    for (int c = 0; c < 16; ++c) {
        uint8_t oa = p.out_addr[c];
        if (oa < 1 || oa > MAX_ADDR) return INF_COST;
        uint64_t bit = (1ULL << oa);
        if (!(written_mask & bit) || (out_mask & bit)) return INF_COST;
        out_mask |= bit;
        if (mem_tag[oa] != tag_subsum(c, 15)) return INF_COST;
        cost += ADDR_COST[oa];
    }
    return cost;
}

std::string emit_concrete_ir(const ConcreteProg& p) {
    std::ostringstream oss;
    for (int u = 0; u < 32; ++u) {
        if (u) oss << ',';
        oss << static_cast<int>(p.in_addr[u]);
    }
    oss << '\n';
    for (int i = 0; i < p.n_ops; ++i) {
        const PhysOp& op = p.ops[i];
        if (op.kind == OP_COPY) {
            oss << "copy " << static_cast<int>(op.dst) << ',' << static_cast<int>(op.s1) << '\n';
        } else if (op.kind == OP_MUL) {
            oss << "mul " << static_cast<int>(op.dst) << ',' << static_cast<int>(op.s1)
                << ',' << static_cast<int>(op.s2) << '\n';
        } else {
            oss << "add " << static_cast<int>(op.dst) << ',' << static_cast<int>(op.s1)
                << ',' << static_cast<int>(op.s2) << '\n';
        }
    }
    for (int c = 0; c < 16; ++c) {
        if (c) oss << ',';
        oss << static_cast<int>(p.out_addr[c]);
    }
    oss << '\n';
    return oss.str();
}

// ============================================================================
// Standalone Full Symbolic Z[x_0..x_31] Degree-<=2 Verifier (mirrors matmul.score_4x4)
// ============================================================================
struct PolyZ {
    int64_t c0 = 0;
    std::array<int64_t, 32> c1{};
    std::array<std::array<int64_t, 32>, 32> c2{};

    int max_degree() const {
        for (int u = 0; u < 32; ++u)
            for (int v = u; v < 32; ++v)
                if (c2[u][v] != 0) return 2;
        for (int u = 0; u < 32; ++u)
            if (c1[u] != 0) return 1;
        if (c0 != 0) return 0;
        return -1;
    }
};

static inline int exact_addr_cost(int a) {
    int r = 1;
    while (r * r < a) ++r;
    return r;
}

static std::vector<int> split_ints_csv(const std::string& s) {
    std::vector<int> res;
    std::stringstream ss(s);
    std::string tok;
    while (std::getline(ss, tok, ',')) {
        size_t b = tok.find_first_not_of(" \t\r\n");
        size_t e = tok.find_last_not_of(" \t\r\n");
        if (b == std::string::npos) throw std::runtime_error("empty integer token");
        res.push_back(std::stoi(tok.substr(b, e - b + 1)));
    }
    return res;
}

int score_4x4_exact(const std::string& ir_raw) {
    std::string ir = ir_raw;
    for (char& ch : ir)
        if (ch == ';') ch = '\n';

    std::vector<std::string> lines;
    {
        std::stringstream ss(ir);
        std::string ln;
        while (std::getline(ss, ln)) {
            size_t b = ln.find_first_not_of(" \t\r\n");
            if (b == std::string::npos) continue;
            size_t e = ln.find_last_not_of(" \t\r\n");
            lines.push_back(ln.substr(b, e - b + 1));
        }
    }
    if (lines.size() < 2) return -1;

    std::vector<int> input_addrs = split_ints_csv(lines.front());
    std::vector<int> output_addrs = split_ints_csv(lines.back());
    if (input_addrs.size() != 32 || output_addrs.size() != 16) return -1;

    std::unordered_set<int> in_set;
    for (int a : input_addrs) {
        if (a < 1) return -1;
        if (!in_set.insert(a).second) return -1;
    }
    std::unordered_set<int> out_set;
    for (int a : output_addrs) {
        if (a < 1) return -1;
        if (!out_set.insert(a).second) return -1;
    }

    std::unordered_map<int, PolyZ> mem;
    std::unordered_set<int> written_addrs;
    for (int u = 0; u < 32; ++u) {
        PolyZ p;
        p.c1[u] = 1;
        mem[input_addrs[u]] = p;
    }

    int cost = 0;
    for (size_t li = 1; li + 1 < lines.size(); ++li) {
        const std::string& ln = lines[li];
        size_t sp = ln.find(' ');
        if (sp == std::string::npos) return -1;
        std::string head = ln.substr(0, sp);
        std::vector<int> oprs = split_ints_csv(ln.substr(sp + 1));
        for (int a : oprs)
            if (a < 1) return -1;

        if (head == "copy") {
            if (oprs.size() != 2) return -1;
            int dst = oprs[0], src = oprs[1];
            auto it = mem.find(src);
            if (it == mem.end()) return -1;
            cost += exact_addr_cost(src);
            PolyZ val = it->second;
            mem[dst] = val;
            written_addrs.insert(dst);
        } else if (head == "add" || head == "sub" || head == "mul") {
            int dst, s1, s2;
            if (oprs.size() == 3) {
                dst = oprs[0];
                s1 = oprs[1];
                s2 = oprs[2];
            } else if (oprs.size() == 2) {
                dst = oprs[0];
                s1 = oprs[0];
                s2 = oprs[1];
            } else {
                return -1;
            }
            auto it1 = mem.find(s1);
            auto it2 = mem.find(s2);
            if (it1 == mem.end() || it2 == mem.end()) return -1;
            cost += exact_addr_cost(s1) + exact_addr_cost(s2);
            const PolyZ& A = it1->second;
            const PolyZ& B = it2->second;
            PolyZ R;
            if (head == "add" || head == "sub") {
                int64_t sgn = (head == "add") ? 1 : -1;
                R.c0 = A.c0 + sgn * B.c0;
                for (int u = 0; u < 32; ++u) R.c1[u] = A.c1[u] + sgn * B.c1[u];
                for (int u = 0; u < 32; ++u)
                    for (int v = u; v < 32; ++v)
                        R.c2[u][v] = A.c2[u][v] + sgn * B.c2[u][v];
            } else {
                int dA = A.max_degree();
                int dB = B.max_degree();
                if (dA >= 0 && dB >= 0) {
                    if (dA + dB > 2) return -1;
                    R.c0 = A.c0 * B.c0;
                    for (int u = 0; u < 32; ++u) {
                        R.c1[u] += A.c0 * B.c1[u] + B.c0 * A.c1[u];
                    }
                    for (int u = 0; u < 32; ++u) {
                        for (int v = u; v < 32; ++v) {
                            R.c2[u][v] += A.c0 * B.c2[u][v] + B.c0 * A.c2[u][v];
                        }
                    }
                    for (int u = 0; u < 32; ++u) {
                        if (A.c1[u] == 0) continue;
                        for (int v = 0; v < 32; ++v) {
                            if (B.c1[v] == 0) continue;
                            int lo = std::min(u, v), hi = std::max(u, v);
                            R.c2[lo][hi] += A.c1[u] * B.c1[v];
                        }
                    }
                }
            }
            mem[dst] = R;
            written_addrs.insert(dst);
        } else {
            return -1;
        }
    }

    for (int c = 0; c < 16; ++c) {
        int out_a = output_addrs[c];
        if (!written_addrs.count(out_a)) return -1;
        auto it = mem.find(out_a);
        if (it == mem.end()) return -1;
        cost += exact_addr_cost(out_a);
        const PolyZ& P = it->second;
        if (P.c0 != 0) return -1;
        for (int u = 0; u < 32; ++u)
            if (P.c1[u] != 0) return -1;
        int row = c / 4, col = c % 4;
        for (int u = 0; u < 32; ++u) {
            for (int v = u; v < 32; ++v) {
                int64_t exp_val = 0;
                for (int k = 0; k < 4; ++k) {
                    if (u == 4 * row + k && v == 16 + 4 * k + col) exp_val = 1;
                }
                if (P.c2[u][v] != exp_val) return -1;
            }
        }
    }
    return cost;
}

ConcreteProg parse_concrete_ir(const std::string& ir_raw) {
    std::string ir = ir_raw;
    for (char& ch : ir)
        if (ch == ';') ch = '\n';

    std::vector<std::string> lines;
    {
        std::stringstream ss(ir);
        std::string ln;
        while (std::getline(ss, ln)) {
            size_t b = ln.find_first_not_of(" \t\r\n");
            if (b == std::string::npos) continue;
            size_t e = ln.find_last_not_of(" \t\r\n");
            lines.push_back(ln.substr(b, e - b + 1));
        }
    }
    if (lines.size() < 2) throw std::runtime_error("IR too short");

    std::vector<int> input_addrs = split_ints_csv(lines.front());
    std::vector<int> output_addrs = split_ints_csv(lines.back());
    if (input_addrs.size() != 32 || output_addrs.size() != 16)
        throw std::runtime_error("Expected 32 inputs and 16 outputs");

    ConcreteProg p{};
    for (int u = 0; u < 32; ++u) {
        int a = input_addrs[u];
        if (a < 1 || a > MAX_ADDR) throw std::runtime_error("Input addr out of range");
        p.in_addr[u] = static_cast<uint8_t>(a);
    }

    p.n_ops = 0;
    for (size_t li = 1; li + 1 < lines.size(); ++li) {
        if (p.n_ops >= MAX_OPS) throw std::runtime_error("Too many ops in IR");
        const std::string& ln = lines[li];
        size_t sp = ln.find(' ');
        std::string head = ln.substr(0, sp);
        std::vector<int> oprs = split_ints_csv(ln.substr(sp + 1));
        if (head == "copy") {
            p.ops[p.n_ops++] = PhysOp{
                OP_COPY,
                static_cast<uint8_t>(oprs[0]),
                static_cast<uint8_t>(oprs[1]),
                0
            };
        } else if (head == "mul" || head == "add") {
            uint8_t knd = (head == "mul") ? OP_MUL : OP_ADD;
            int dst = oprs[0];
            int s1 = (oprs.size() == 3) ? oprs[1] : oprs[0];
            int s2 = (oprs.size() == 3) ? oprs[2] : oprs[1];
            p.ops[p.n_ops++] = PhysOp{
                knd,
                static_cast<uint8_t>(dst),
                static_cast<uint8_t>(s1),
                static_cast<uint8_t>(s2)
            };
        } else {
            throw std::runtime_error("Unsupported op in parser: " + head);
        }
    }

    for (int c = 0; c < 16; ++c) {
        int oa = output_addrs[c];
        if (oa < 1 || oa > MAX_ADDR) throw std::runtime_error("Output addr out of range");
        p.out_addr[c] = static_cast<uint8_t>(oa);
    }
    return p;
}

static std::string read_text_file(const fs::path& path) {
    std::ifstream ifs(path);
    if (!ifs) throw std::runtime_error("Cannot open file: " + path.string());
    std::ostringstream ss;
    ss << ifs.rdbuf();
    return ss.str();
}

// ============================================================================
// Exact O(N) Liveness, SSA Linkage & Semantic Trace Analysis
// ============================================================================
struct TraceInfo {
    int nV;
    int birth[MAX_VALS];      // 0 for inputs 0..31; i+1 for op i (0 <= i < n_ops)
    int last_read[MAX_VALS];  // 1..n_ops for internal op reads, n_ops+1 for exit, 0 if unread
    int nreads[MAX_VALS];
    uint8_t phys_addr[MAX_VALS];
    uint16_t sem_tag[MAX_VALS];
    int op_s1_ssa[MAX_OPS];
    int op_s2_ssa[MAX_OPS];
    int out_ssa[16];
    uint64_t live_after_step[MAX_OPS + 1]; // [0]=before op 0, [i+1]=after op i (before op i+1)
    uint64_t init_mask;
    int n_copies;
};

bool build_trace_info(const ConcreteProg& p, TraceInfo& ti) {
    if (p.n_ops < 64 || p.n_ops > MAX_OPS) return false;
    const int M = p.n_ops;
    ti.nV = 32 + M;
    ti.init_mask = 0;
    ti.n_copies = 0;

    for (int v = 0; v < ti.nV; ++v) {
        ti.birth[v] = 0;
        ti.last_read[v] = 0;
        ti.nreads[v] = 0;
    }

    int mem_ssa[64];
    uint16_t mem_sem[64];
    std::fill(std::begin(mem_ssa), std::end(mem_ssa), -1);
    std::memset(mem_sem, 0, sizeof(mem_sem));

    for (int u = 0; u < 32; ++u) {
        uint8_t a = p.in_addr[u];
        if (a < 1 || a > MAX_ADDR) return false;
        uint64_t bit = (1ULL << a);
        if (ti.init_mask & bit) return false;
        ti.init_mask |= bit;
        mem_ssa[a] = u;
        mem_sem[a] = tag_input(u);
        ti.phys_addr[u] = a;
        ti.sem_tag[u] = tag_input(u);
    }

    uint64_t written_mask = 0;
    for (int i = 0; i < M; ++i) {
        const PhysOp& op = p.ops[i];
        int step = i + 1;
        int vd = 32 + i;
        if (op.dst < 1 || op.dst > MAX_ADDR || op.s1 < 1 || op.s1 > MAX_ADDR) return false;
        int v1 = mem_ssa[op.s1];
        if (v1 < 0) return false;
        ti.op_s1_ssa[i] = v1;
        ti.last_read[v1] = step;
        ti.nreads[v1]++;

        uint16_t out_sem = 0;
        if (op.kind == OP_COPY) {
            ti.op_s2_ssa[i] = -1;
            out_sem = mem_sem[op.s1];
            ti.n_copies++;
        } else {
            if (op.s2 < 1 || op.s2 > MAX_ADDR) return false;
            int v2 = mem_ssa[op.s2];
            if (v2 < 0) return false;
            ti.op_s2_ssa[i] = v2;
            ti.last_read[v2] = step;
            ti.nreads[v2]++;
            uint16_t t1 = mem_sem[op.s1], t2 = mem_sem[op.s2];
            if (op.kind == OP_MUL) {
                if (!is_input_tag(t1) || !is_input_tag(t2)) return false;
                int u1 = t1 - 1, u2 = t2 - 1;
                int r, k, j;
                if (u1 < 16 && u2 >= 16) {
                    r = u1 >> 2; k = u1 & 3;
                    if (((u2 - 16) >> 2) != k) return false;
                    j = (u2 - 16) & 3;
                } else if (u2 < 16 && u1 >= 16) {
                    r = u2 >> 2; k = u2 & 3;
                    if (((u1 - 16) >> 2) != k) return false;
                    j = (u1 - 16) & 3;
                } else {
                    return false;
                }
                out_sem = tag_subsum((r << 2) | j, 1 << k);
            } else if (op.kind == OP_ADD) {
                if (!is_subsum_tag(t1) || !is_subsum_tag(t2)) return false;
                int c1 = subsum_cell(t1), m1 = subsum_mask(t1);
                int c2 = subsum_cell(t2), m2 = subsum_mask(t2);
                if (c1 != c2 || (m1 & m2) != 0) return false;
                out_sem = tag_subsum(c1, m1 | m2);
            } else {
                return false;
            }
        }
        mem_ssa[op.dst] = vd;
        mem_sem[op.dst] = out_sem;
        written_mask |= (1ULL << op.dst);
        ti.birth[vd] = step;
        ti.phys_addr[vd] = op.dst;
        ti.sem_tag[vd] = out_sem;
    }

    uint64_t out_mask = 0;
    for (int c = 0; c < 16; ++c) {
        uint8_t oa = p.out_addr[c];
        if (oa < 1 || oa > MAX_ADDR) return false;
        uint64_t bit = (1ULL << oa);
        if (!(written_mask & bit) || (out_mask & bit)) return false;
        out_mask |= bit;
        int vo = mem_ssa[oa];
        if (vo < 32 || mem_sem[oa] != tag_subsum(c, 15)) return false;
        ti.out_ssa[c] = vo;
        ti.last_read[vo] = M + 1;
        ti.nreads[vo]++;
    }

    uint64_t live = out_mask;
    ti.live_after_step[M] = live;
    for (int i = M - 1; i >= 0; --i) {
        live &= ~(1ULL << p.ops[i].dst);
        live |= (1ULL << p.ops[i].s1);
        if (p.ops[i].kind != OP_COPY) live |= (1ULL << p.ops[i].s2);
        ti.live_after_step[i] = live;
    }
    return true;
}

inline bool can_recolor_ssa_val(const ConcreteProg& p, const TraceInfo& ti, int v, uint8_t new_a) {
    if (new_a < 1 || new_a > MAX_ADDR || new_a == ti.phys_addr[v]) return false;
    int e_step = ti.last_read[v];
    if (v < 32) {
        if (ti.init_mask & (1ULL << new_a)) return false;
        int lim = std::min(p.n_ops - 1, e_step - 2);
        for (int j = 0; j <= lim; ++j) {
            if (p.ops[j].dst == new_a) return false;
        }
        return true;
    } else {
        int i = v - 32;
        if (ti.live_after_step[i + 1] & (1ULL << new_a)) return false;
        if (e_step <= i + 1) return true;
        int lim = std::min(p.n_ops - 1, e_step - 2);
        for (int j = i + 1; j <= lim; ++j) {
            if (p.ops[j].dst == new_a) return false;
        }
        return true;
    }
}

inline void apply_recolor_ssa_val(ConcreteProg& p, const TraceInfo& ti, int v, uint8_t new_a) {
    if (v < 32) {
        p.in_addr[v] = new_a;
    } else {
        p.ops[v - 32].dst = new_a;
    }
    int k_start = (v < 32) ? 0 : (v - 32 + 1);
    for (int k = k_start; k < p.n_ops; ++k) {
        if (ti.op_s1_ssa[k] == v) p.ops[k].s1 = new_a;
        if (ti.op_s2_ssa[k] == v) p.ops[k].s2 = new_a;
    }
    if (ti.last_read[v] == p.n_ops + 1) {
        for (int c = 0; c < 16; ++c) {
            if (ti.out_ssa[c] == v) p.out_addr[c] = new_a;
        }
    }
}

// Optional polish: reroute any read to a strictly cheaper surviving replica holding identical tag
void reroute_to_cheapest_replicas(ConcreteProg& p) {
    uint64_t replicas[MAX_TAGS];
    uint16_t mem_tag[64];
    std::memset(replicas, 0, sizeof(replicas));
    std::memset(mem_tag, 0, sizeof(mem_tag));

    uint64_t written_mask = 0;
    for (int u = 0; u < 32; ++u) {
        uint8_t a = p.in_addr[u];
        uint16_t t = tag_input(u);
        mem_tag[a] = t;
        replicas[t] |= (1ULL << a);
    }

    for (int i = 0; i < p.n_ops; ++i) {
        PhysOp& op = p.ops[i];
        uint16_t t1 = mem_tag[op.s1];
        if (!t1) return;
        op.s1 = static_cast<uint8_t>(__builtin_ctzll(replicas[t1]));
        uint16_t out_t = t1;
        if (op.kind != OP_COPY) {
            uint16_t t2 = mem_tag[op.s2];
            if (!t2) return;
            op.s2 = static_cast<uint8_t>(__builtin_ctzll(replicas[t2]));
            if (op.kind == OP_MUL) {
                int u1 = t1 - 1, u2 = t2 - 1;
                int r = (u1 < 16) ? (u1 >> 2) : (u2 >> 2);
                int k = (u1 < 16) ? (u1 & 3) : (u2 & 3);
                int j = (u1 < 16) ? ((u2 - 16) & 3) : ((u1 - 16) & 3);
                out_t = tag_subsum((r << 2) | j, 1 << k);
            } else {
                out_t = tag_subsum(subsum_cell(t1), subsum_mask(t1) | subsum_mask(t2));
            }
        }
        uint16_t old_t = mem_tag[op.dst];
        if (old_t) replicas[old_t] &= ~(1ULL << op.dst);
        mem_tag[op.dst] = out_t;
        replicas[out_t] |= (1ULL << op.dst);
        written_mask |= (1ULL << op.dst);
    }

    for (int c = 0; c < 16; ++c) {
        uint64_t m = replicas[tag_subsum(c, 15)] & written_mask;
        if (m) p.out_addr[c] = static_cast<uint8_t>(__builtin_ctzll(m));
    }
}

// ============================================================================
// Fast In-C++ Dead-Copy Pruner & Exact Per-Tier (2t-1) Repacker
// ============================================================================
void prune_dead_copies_concrete(ConcreteProg& p, bool respect_min_copies = true) {
    while (true) {
        TraceInfo ti;
        if (!build_trace_info(p, ti)) return;
        if (respect_min_copies && ti.n_copies <= MIN_COPIES) return;
        int victim = -1;
        for (int i = 0; i < p.n_ops; ++i) {
            if (p.ops[i].kind == OP_COPY && ti.nreads[32 + i] == 0) {
                // Deleting an unread op is safe ONLY if its dst didn't need to kill an earlier live value;
                // because it had 0 reads, nobody read its dst anyway!
                victim = i;
                break;
            }
        }
        if (victim < 0) break;
        ConcreteProg cand = p;
        for (int i = victim; i + 1 < cand.n_ops; ++i) cand.ops[i] = cand.ops[i + 1];
        cand.n_ops--;
        if (eval_and_verify_classical(cand) < INF_COST) {
            p = cand;
        } else {
            break;
        }
    }
}

int ssa_tier_repack_concrete(ConcreteProg& p, int cur_cost) {
    ConcreteProg cand = p;
    prune_dead_copies_concrete(cand, /*respect_min_copies=*/true);

    TraceInfo ti;
    if (!build_trace_info(cand, ti)) return cur_cost;

    const int M = cand.n_ops;
    const int nV = ti.nV;
    int b_iv[MAX_VALS];
    int e_iv[MAX_VALS];
    uint8_t tier[MAX_VALS];

    for (int v = 0; v < nV; ++v) {
        b_iv[v] = ti.birth[v];
        e_iv[v] = std::max(ti.birth[v] + 1, ti.last_read[v]);
        tier[v] = ADDR_COST[ti.phys_addr[v]];
        if (tier[v] < 1 || tier[v] > 8) return cur_cost;
    }

    static constexpr int TIER_CAP[9] = {0, 1, 3, 5, 7, 9, 11, 13, 15};
    uint8_t load[MAX_OPS + 2][9];
    std::memset(load, 0, sizeof(load));

    for (int v = 0; v < nV; ++v) {
        uint8_t tv = tier[v];
        for (int g = b_iv[v] + 1; g <= e_iv[v]; ++g) {
            load[g][tv]++;
        }
    }
    for (int g = 1; g <= M + 1; ++g)
        for (int t = 1; t <= 8; ++t)
            if (load[g][t] > TIER_CAP[t]) return cur_cost;

    int order[MAX_VALS];
    std::iota(order, order + nV, 0);
    std::sort(order, order + nV, [&](int a, int b) { return ti.nreads[a] > ti.nreads[b]; });

    auto can_add = [&](int v, int tk) -> bool {
        int cap = TIER_CAP[tk];
        for (int g = b_iv[v] + 1; g <= e_iv[v]; ++g)
            if (load[g][tk] >= cap) return false;
        return true;
    };
    auto apply_mv = [&](int v, int old_t, int new_t) {
        for (int g = b_iv[v] + 1; g <= e_iv[v]; ++g) {
            load[g][old_t]--;
            load[g][new_t]++;
        }
        tier[v] = static_cast<uint8_t>(new_t);
    };

    bool improved = true;
    int passes = 0;
    while (improved && passes++ < 6) {
        improved = false;
        for (int idx = 0; idx < nV; ++idx) {
            int v = order[idx];
            int tv = tier[v];
            for (int tk = 1; tk < tv; ++tk) {
                if (can_add(v, tk)) {
                    apply_mv(v, tv, tk);
                    improved = true;
                    break;
                }
            }
        }
        for (int i = 0; i < nV; ++i) {
            int v = order[i];
            int tv = tier[v];
            if (tv <= 1) continue;
            int bv = b_iv[v] + 1, dv = e_iv[v];
            for (int j = nV - 1; j > i; --j) {
                int u = order[j];
                if (ti.nreads[u] >= ti.nreads[v]) continue;
                int tu = tier[u];
                if (tu >= tv) continue;
                int bu = b_iv[u] + 1, du = e_iv[u];
                bool ok = true;
                int cap_u = TIER_CAP[tu], cap_v = TIER_CAP[tv];
                for (int g = bv; g <= dv; ++g) {
                    int rem_u = (g >= bu && g <= du) ? 1 : 0;
                    if (load[g][tu] - rem_u >= cap_u) { ok = false; break; }
                }
                if (!ok) continue;
                for (int g = bu; g <= du; ++g) {
                    int rem_v = (g >= bv && g <= dv) ? 1 : 0;
                    if (load[g][tv] - rem_v >= cap_v) { ok = false; break; }
                }
                if (ok) {
                    apply_mv(u, tu, tv);
                    apply_mv(v, tv, tu);
                    tv = tu;
                    improved = true;
                    if (tv <= 1) break;
                }
            }
        }
        for (int i = 0; i < nV; ++i) {
            int v = order[i];
            int tv = tier[v];
            if (tv <= 2 || ti.nreads[v] < 3) continue;
            int tu = tv - 1;
            int bv = b_iv[v] + 1, dv = e_iv[v];
            int cap_u = TIER_CAP[tu], cap_v = TIER_CAP[tv];
            int ov_lo = M + 2, ov_hi = -1;
            for (int g = bv; g <= dv; ++g) {
                if (load[g][tu] >= cap_u) {
                    if (g < ov_lo) ov_lo = g;
                    if (g > ov_hi) ov_hi = g;
                }
            }
            if (ov_lo > ov_hi) continue;
            bool done_v = false;
            for (int a = nV - 1; a >= 0 && !done_v; --a) {
                int u1 = order[a];
                if (tier[u1] != tu || ti.nreads[u1] >= ti.nreads[v] - 1) continue;
                int bu1 = b_iv[u1] + 1, du1 = e_iv[u1];
                if (bu1 > ov_lo || du1 < ov_lo) continue;
                for (int b = nV - 1; b >= 0; --b) {
                    int u2 = order[b];
                    if (u2 == u1 || tier[u2] != tu) continue;
                    if (ti.nreads[u1] + ti.nreads[u2] >= ti.nreads[v]) continue;
                    int bu2 = b_iv[u2] + 1, du2 = e_iv[u2];
                    if (du1 >= bu2 || du2 < ov_hi) continue;
                    bool ok = true;
                    for (int g = bv; g <= dv; ++g) {
                        int rem = ((g >= bu1 && g <= du1) ? 1 : 0) + ((g >= bu2 && g <= du2) ? 1 : 0);
                        if (load[g][tu] - rem >= cap_u) { ok = false; break; }
                    }
                    if (!ok) continue;
                    for (int g = bu1; g <= du1; ++g) {
                        int rem = (g >= bv && g <= dv) ? 1 : 0;
                        if (load[g][tv] - rem >= cap_v) { ok = false; break; }
                    }
                    if (!ok) continue;
                    for (int g = bu2; g <= du2; ++g) {
                        int rem = (g >= bv && g <= dv) ? 1 : 0;
                        if (load[g][tv] - rem >= cap_v) { ok = false; break; }
                    }
                    if (ok) {
                        apply_mv(u1, tu, tv);
                        apply_mv(u2, tu, tv);
                        apply_mv(v, tv, tu);
                        improved = true;
                        done_v = true;
                        break;
                    }
                }
            }
        }
    }

    uint8_t new_addr[MAX_VALS] = {0};
    for (int t = 1; t <= 8; ++t) {
        int members[MAX_VALS];
        int nm = 0;
        for (int v = 0; v < nV; ++v)
            if (tier[v] == t) members[nm++] = v;
        if (nm == 0) continue;
        std::sort(members, members + nm, [&](int a, int b) {
            if (b_iv[a] != b_iv[b]) return b_iv[a] < b_iv[b];
            return e_iv[a] < e_iv[b];
        });
        int cap = TIER_CAP[t];
        int base_addr = (t - 1) * (t - 1) + 1;
        int free_after[16];
        for (int c = 0; c < cap; ++c) free_after[c] = -1;
        for (int idx = 0; idx < nm; ++idx) {
            int v = members[idx];
            int chosen = -1;
            for (int c = 0; c < cap; ++c) {
                if (free_after[c] <= b_iv[v]) {
                    chosen = c;
                    break;
                }
            }
            if (chosen < 0 || base_addr + chosen > MAX_ADDR) return cur_cost;
            free_after[chosen] = e_iv[v];
            new_addr[v] = static_cast<uint8_t>(base_addr + chosen);
        }
    }

    ConcreteProg rep{};
    rep.n_ops = M;
    for (int u = 0; u < 32; ++u) rep.in_addr[u] = new_addr[u];
    for (int i = 0; i < M; ++i) {
        rep.ops[i].kind = cand.ops[i].kind;
        rep.ops[i].dst = new_addr[32 + i];
        rep.ops[i].s1 = new_addr[ti.op_s1_ssa[i]];
        rep.ops[i].s2 = (cand.ops[i].kind == OP_COPY) ? 0 : new_addr[ti.op_s2_ssa[i]];
    }
    for (int c = 0; c < 16; ++c) rep.out_addr[c] = new_addr[ti.out_ssa[c]];

    int nc = eval_and_verify_classical(rep);
    if (nc <= cur_cost) {
        p = rep;
        return nc;
    }
    return cur_cost;
}

// ============================================================================
// Wave 3 Dynamic-Copy & Physical-IR Mutation Operators
// ============================================================================

// 1. Live-Range Split / Persistent Mid-Program Compaction / t=0 Multi-Opening (INSERT_COPY)
bool mut_insert_copy(ConcreteProg& p, const TraceInfo& ti, Rng& rng, int max_a) {
    if (ti.n_copies >= MAX_COPIES || p.n_ops >= MAX_OPS - 1) return false;

    uint32_t mode = rng.bounded(10);
    if (mode < 7) {
        // Mode A: Split >= 2 reads of an SSA value in addr_src >= 7 into a DEAD fast slot in 1..9!
        int cands[2 * MAX_VALS];
        int nc = 0;
        for (int v = 0; v < ti.nV; ++v) {
            int op_reads = ti.nreads[v] - ((ti.last_read[v] == p.n_ops + 1) ? 1 : 0);
            if (op_reads >= 2 && ti.phys_addr[v] >= 7) {
                cands[nc++] = v;
                if (ti.phys_addr[v] >= 17) cands[nc++] = v; // double weight for Tier 5/6/7 (e.g. 24,20,21,25!)
            }
        }
        if (nc == 0) return false;

        int v = cands[rng.bounded(nc)];
        uint8_t src_a = ti.phys_addr[v];

        int uses[MAX_OPS];
        int nu = 0;
        int k_start = (v < 32) ? 0 : (v - 32 + 1);
        for (int k = k_start; k < p.n_ops; ++k) {
            if (ti.op_s1_ssa[k] == v || ti.op_s2_ssa[k] == v) {
                uses[nu++] = k;
            }
        }
        if (nu < 2) return false;

        int idx_lo = 0, idx_hi = nu - 1;
        if (rng.bounded(10) < 6) {
            // Suffix compaction (last r >= 2 reads -> frees src_a early!)
            int r = rng.range(2, std::min(4, nu));
            idx_lo = nu - r;
            idx_hi = nu - 1;
        } else {
            int r = rng.range(2, std::min(3, nu));
            idx_lo = rng.range(0, nu - r);
            idx_hi = idx_lo + r - 1;
        }

        int earliest_ins = std::max(ti.birth[v], (idx_lo > 0 && rng.bounded(3) > 0) ? (uses[idx_lo - 1] + 1) : ti.birth[v]);
        int ins_idx = uses[idx_lo];
        if (rng.bounded(3) == 0 && earliest_ins < ins_idx) {
            ins_idx = std::max(earliest_ins, ins_idx - rng.range(1, 3));
        }
        int end_op = uses[idx_hi];

        int hi_fast = (src_a >= 26) ? std::min(16, max_a) : std::min(9, max_a);
        uint8_t valid_dsts[16];
        int nvd = 0;
        for (int a = 1; a <= hi_fast; ++a) {
            if (a >= src_a) break;
            bool dead_before = (ins_idx > 0) ? !(ti.live_after_step[ins_idx] & (1ULL << a))
                                             : !(ti.init_mask & (1ULL << a));
            if (!dead_before) continue;
            bool clob = false;
            for (int k = ins_idx; k < end_op; ++k) {
                if (p.ops[k].dst == a) { clob = true; break; }
            }
            if (!clob) valid_dsts[nvd++] = static_cast<uint8_t>(a);
        }
        if (nvd == 0) return false;

        // Strongly prefer cheapest available fast slot (addr 1, then 2..4, then 5..9)
        uint8_t a_dst = valid_dsts[0];
        if (nvd > 1 && rng.bounded(3) == 0) {
            a_dst = valid_dsts[rng.bounded(std::min(nvd, 3))];
        }

        // Rewrite uses[idx_lo .. idx_hi] of v from src_a to a_dst
        for (int ui = idx_lo; ui <= idx_hi; ++ui) {
            int k = uses[ui];
            if (ti.op_s1_ssa[k] == v) p.ops[k].s1 = a_dst;
            if (ti.op_s2_ssa[k] == v) p.ops[k].s2 = a_dst;
        }
        // Insert copy a_dst, src_a at ins_idx
        for (int k = p.n_ops; k > ins_idx; --k) p.ops[k] = p.ops[k - 1];
        p.ops[ins_idx] = PhysOp{OP_COPY, a_dst, src_a, 0};
        p.n_ops++;

        // Bonus: if suffix compaction freed src_a, try dropping a later high-tier output/def into src_a!
        if (idx_hi == nu - 1 && ti.last_read[v] <= p.n_ops - 1 && rng.bounded(2) == 0) {
            TraceInfo ti2;
            if (build_trace_info(p, ti2)) {
                for (int c = 0; c < 16; ++c) {
                    int vo = ti2.out_ssa[c];
                    if (ADDR_COST[ti2.phys_addr[vo]] > ADDR_COST[src_a] &&
                        can_recolor_ssa_val(p, ti2, vo, src_a)) {
                        apply_recolor_ssa_val(p, ti2, vo, src_a);
                        break;
                    }
                }
            }
        }
        return true;
    } else {
        // Mode B: t=0 / Early Opening Backup!
        // Either back up an existing fast input (in 1..9) to an empty 17..max_a slot,
        // OR swap a Row-0/1 B-input into 1..4 + back it up to an empty 17..max_a slot (34,35,36)!
        uint8_t empty_init[32];
        int ne = 0;
        for (int a = 17; a <= max_a; ++a) {
            if (!(ti.init_mask & (1ULL << a))) empty_init[ne++] = static_cast<uint8_t>(a);
        }
        if (ne == 0) return false;
        uint8_t a_bak = empty_init[rng.bounded(ne)];

        // Pick an input u that has >= 2 op reads and whose first read is early (< 32)
        int cand_u[32];
        int ncu = 0;
        for (int u = 0; u < 32; ++u) {
            if (ti.nreads[u] >= 3) {
                for (int k = 0; k < std::min(30, p.n_ops); ++k) {
                    if (ti.op_s1_ssa[k] == u || ti.op_s2_ssa[k] == u) {
                        cand_u[ncu++] = u;
                        break;
                    }
                }
            }
        }
        if (ncu == 0) return false;
        int u = cand_u[rng.bounded(ncu)];

        int uses[MAX_OPS];
        int nu = 0;
        for (int k = 0; k < p.n_ops; ++k) {
            if (ti.op_s1_ssa[k] == u || ti.op_s2_ssa[k] == u) uses[nu++] = k;
        }
        if (nu < 2) return false;

        // Check a_bak is not written before u's last read
        for (int k = 0; k < uses[nu - 1]; ++k) {
            if (p.ops[k].dst == a_bak) return false;
        }

        if (p.in_addr[u] <= 9) {
            uint8_t fast_a = p.in_addr[u];
            int n_early = (nu >= 3 && rng.bounded(3) == 0) ? 2 : 1;
            for (int ui = n_early; ui < nu; ++ui) {
                int k = uses[ui];
                if (ti.op_s1_ssa[k] == u) p.ops[k].s1 = a_bak;
                if (ti.op_s2_ssa[k] == u) p.ops[k].s2 = a_bak;
            }
            for (int k = p.n_ops; k > 0; --k) p.ops[k] = p.ops[k - 1];
            p.ops[0] = PhysOp{OP_COPY, a_bak, fast_a, 0};
            p.n_ops++;
            return true;
        } else {
            // Swap u (currently at slow_a >= 10) with an input w at fast_a in 1..4 whose first read > uses[0]!
            int fast_w[4];
            int nfw = 0;
            for (int w = 0; w < 32; ++w) {
                if (p.in_addr[w] <= 4) {
                    int w_first = p.n_ops;
                    for (int k = 0; k < p.n_ops; ++k) {
                        if (ti.op_s1_ssa[k] == w || ti.op_s2_ssa[k] == w) { w_first = k; break; }
                    }
                    if (w_first > uses[0]) fast_w[nfw++] = w;
                }
            }
            if (nfw == 0) return false;
            int w = fast_w[rng.bounded(nfw)];
            uint8_t fast_a = p.in_addr[w];
            uint8_t slow_a = p.in_addr[u];

            // Ensure slow_a is not written before w's last read, and fast_a is not written before uses[0]
            int w_last = ti.last_read[w] - 1;
            for (int k = 0; k < w_last; ++k) {
                if (p.ops[k].dst == slow_a) return false;
            }
            for (int k = 0; k < uses[0]; ++k) {
                if (p.ops[k].dst == fast_a) return false;
            }

            p.in_addr[u] = fast_a;
            p.in_addr[w] = slow_a;
            for (int k = 0; k < p.n_ops; ++k) {
                if (ti.op_s1_ssa[k] == w) p.ops[k].s1 = slow_a;
                if (ti.op_s2_ssa[k] == w) p.ops[k].s2 = slow_a;
            }
            // First read of u uses fast_a; remaining reads of u use a_bak!
            int k0 = uses[0];
            if (ti.op_s1_ssa[k0] == u) p.ops[k0].s1 = fast_a;
            if (ti.op_s2_ssa[k0] == u) p.ops[k0].s2 = fast_a;
            for (int ui = 1; ui < nu; ++ui) {
                int k = uses[ui];
                if (ti.op_s1_ssa[k] == u) p.ops[k].s1 = a_bak;
                if (ti.op_s2_ssa[k] == u) p.ops[k].s2 = a_bak;
            }
            for (int k = p.n_ops; k > 0; --k) p.ops[k] = p.ops[k - 1];
            p.ops[0] = PhysOp{OP_COPY, a_bak, fast_a, 0};
            p.n_ops++;
            return true;
        }
    }
}

// 2. Live-Range Coalesce / Conflict-Write Eviction / Reader Peel (DELETE_COPY)
bool mut_delete_copy(ConcreteProg& p, const TraceInfo& ti, Rng& rng, int max_a) {
    if (ti.n_copies <= MIN_COPIES) return false;

    int copy_idxs[MAX_OPS];
    int nc = 0;
    for (int i = 0; i < p.n_ops; ++i)
        if (p.ops[i].kind == OP_COPY) copy_idxs[nc++] = i;
    if (nc == 0) return false;

    int c_idx = copy_idxs[rng.bounded(nc)];
    int v_copy = 32 + c_idx;
    int v_src = ti.op_s1_ssa[c_idx];
    uint8_t d = p.ops[c_idx].dst;
    uint8_t s = p.ops[c_idx].s1;

    if (ti.nreads[v_copy] == 0) {
        for (int i = c_idx; i + 1 < p.n_ops; ++i) p.ops[i] = p.ops[i + 1];
        p.n_ops--;
        return true;
    }

    int last_step = ti.last_read[v_copy];
    // Exit output coalesce requires v_src >= 32 (written by an instruction)
    if (last_step == p.n_ops + 1 && v_src < 32) return false;

    int lim = std::min(p.n_ops - 1, last_step - 2);
    int clob_ops[4];
    int n_clob = 0;
    for (int k = c_idx + 1; k <= lim; ++k) {
        if (p.ops[k].dst == s) {
            if (n_clob < 4) clob_ops[n_clob] = k;
            n_clob++;
        }
    }

    if (n_clob == 0) {
        // Direct coalesce: s is untouched until v_copy's last read!
        apply_recolor_ssa_val(p, ti, v_copy, s);
        for (int i = c_idx; i + 1 < p.n_ops; ++i) p.ops[i] = p.ops[i + 1];
        p.n_ops--;
        return true;
    }

    if (n_clob == 1) {
        // Evict the single conflicting write w_idx on s to a dead register a_free!
        int w_idx = clob_ops[0];
        int v_w = 32 + w_idx;
        for (int a_free = 1; a_free <= max_a; ++a_free) {
            if (a_free == s || a_free == d) continue;
            if (can_recolor_ssa_val(p, ti, v_w, static_cast<uint8_t>(a_free))) {
                ConcreteProg tmp = p;
                apply_recolor_ssa_val(tmp, ti, v_w, static_cast<uint8_t>(a_free));
                TraceInfo ti2;
                if (build_trace_info(tmp, ti2)) {
                    apply_recolor_ssa_val(tmp, ti2, v_copy, s);
                    for (int i = c_idx; i + 1 < tmp.n_ops; ++i) tmp.ops[i] = tmp.ops[i + 1];
                    tmp.n_ops--;
                    p = tmp;
                    return true;
                }
                break;
            }
        }
    }

    // Undo a t=0 input backup copy d, s (move input u's home to d and delete copy!)
    if (c_idx <= 4 && v_src < 32 && !(ti.init_mask & (1ULL << d))) {
        bool d_clob = false;
        int src_lim = std::min(p.n_ops - 1, std::max(ti.last_read[v_src], last_step) - 2);
        for (int k = 0; k <= src_lim; ++k) {
            if (k != c_idx && p.ops[k].dst == d) { d_clob = true; break; }
        }
        if (!d_clob) {
            p.in_addr[v_src] = d;
            for (int k = 0; k < p.n_ops; ++k) {
                if (k == c_idx) continue;
                if (ti.op_s1_ssa[k] == v_src || ti.op_s1_ssa[k] == v_copy) p.ops[k].s1 = d;
                if (ti.op_s2_ssa[k] == v_src || ti.op_s2_ssa[k] == v_copy) p.ops[k].s2 = d;
            }
            for (int i = c_idx; i + 1 < p.n_ops; ++i) p.ops[i] = p.ops[i + 1];
            p.n_ops--;
            return true;
        }
    }

    // Peel first reader of v_copy back to s if s is untouched up to first_read
    if (ti.nreads[v_copy] >= 2) {
        int first_r = -1;
        for (int k = c_idx + 1; k < p.n_ops; ++k) {
            if (ti.op_s1_ssa[k] == v_copy || ti.op_s2_ssa[k] == v_copy) {
                first_r = k;
                break;
            }
        }
        if (first_r > c_idx) {
            bool clob = false;
            for (int k = c_idx + 1; k < first_r; ++k) {
                if (p.ops[k].dst == s) { clob = true; break; }
            }
            if (!clob) {
                if (ti.op_s1_ssa[first_r] == v_copy) p.ops[first_r].s1 = s;
                if (ti.op_s2_ssa[first_r] == v_copy) p.ops[first_r].s2 = s;
                return true;
            }
        }
    }
    return false;
}

// 3. Dead-Slot SSA Definition Recoloring + 2-Arg In-Place <-> 3-Arg Out-of-Place ADD Retargeting
bool mut_recolor_def(ConcreteProg& p, const TraceInfo& ti, Rng& rng, int max_a) {
    int v;
    if (rng.bounded(10) < 4) {
        // Focus specifically on OP_ADD instructions (2-arg in-place <-> 3-arg out-of-place!)
        int add_vs[MAX_OPS];
        int na = 0;
        for (int i = 0; i < p.n_ops; ++i)
            if (p.ops[i].kind == OP_ADD) add_vs[na++] = 32 + i;
        if (na == 0) return false;
        v = add_vs[rng.bounded(na)];
    } else {
        v = rng.bounded(ti.nV);
    }

    uint8_t valid[64];
    int nv = 0;
    for (int a = 1; a <= max_a; ++a) {
        if (can_recolor_ssa_val(p, ti, v, static_cast<uint8_t>(a))) {
            valid[nv++] = static_cast<uint8_t>(a);
        }
    }
    if (nv == 0) return false;

    // For OP_ADD, occasionally prioritize in-place (s1 or s2) or cheapest valid register
    uint8_t chosen = valid[0];
    if (v >= 32 && p.ops[v - 32].kind == OP_ADD && rng.bounded(3) == 0) {
        uint8_t s1 = p.ops[v - 32].s1, s2 = p.ops[v - 32].s2;
        for (int k = 0; k < nv; ++k) {
            if (valid[k] == s1 || valid[k] == s2) {
                chosen = valid[k];
                apply_recolor_ssa_val(p, ti, v, chosen);
                return true;
            }
        }
    }
    if (rng.bounded(5) < 3) {
        // Biased toward cheapest 3 valid slots
        chosen = valid[rng.bounded(std::min(nv, 3))];
    } else {
        chosen = valid[rng.bounded(nv)];
    }
    apply_recolor_ssa_val(p, ti, v, chosen);
    return true;
}

// 4. Exact Connected-Component Kempe-Chain Swap & 3-Cycle on SSA Interference Graph
bool mut_kempe_ssa(ConcreteProg& p, const TraceInfo& ti, Rng& rng, int max_a) {
    uint8_t a = static_cast<uint8_t>(rng.range(1, max_a));
    uint8_t b = static_cast<uint8_t>(rng.range(1, max_a));
    if (a == b) b = static_cast<uint8_t>((a % max_a) + 1);

    const int nV = ti.nV;
    uint8_t col[MAX_VALS];
    int b_iv[MAX_VALS], e_iv[MAX_VALS];
    int a_nodes[MAX_VALS];
    int na = 0;

    for (int v = 0; v < nV; ++v) {
        col[v] = ti.phys_addr[v];
        b_iv[v] = ti.birth[v];
        e_iv[v] = std::max(ti.birth[v] + 1, ti.last_read[v]);
        if (col[v] == a) a_nodes[na++] = v;
    }

    if (rng.bounded(5) == 0 || na == 0) {
        // Global register exchange a <-> b (or 3-cycle a -> b -> c -> a)
        if (rng.bounded(3) == 0) {
            uint8_t c = static_cast<uint8_t>(rng.range(1, max_a));
            if (c == a || c == b) return false;
            for (int v = 0; v < nV; ++v) {
                if (col[v] == a) col[v] = b;
                else if (col[v] == b) col[v] = c;
                else if (col[v] == c) col[v] = a;
            }
        } else {
            for (int v = 0; v < nV; ++v) {
                if (col[v] == a) col[v] = b;
                else if (col[v] == b) col[v] = a;
            }
        }
    } else {
        // Single connected component Kempe chain starting at a random v0 in color a!
        int v0 = a_nodes[rng.bounded(na)];
        bool vis[MAX_VALS] = {false};
        int queue[MAX_VALS];
        int qh = 0, qt = 0;
        vis[v0] = true;
        queue[qt++] = v0;
        while (qh < qt) {
            int u = queue[qh++];
            for (int w = 0; w < nV; ++w) {
                if (!vis[w] && (col[w] == a || col[w] == b)) {
                    if (std::max(b_iv[u], b_iv[w]) < std::min(e_iv[u], e_iv[w])) {
                        vis[w] = true;
                        queue[qt++] = w;
                    }
                }
            }
        }
        for (int k = 0; k < qt; ++k) {
            int u = queue[k];
            col[u] = (col[u] == a) ? b : a;
        }
    }

    for (int u = 0; u < 32; ++u) p.in_addr[u] = col[u];
    for (int i = 0; i < p.n_ops; ++i) {
        p.ops[i].dst = col[32 + i];
        p.ops[i].s1 = col[ti.op_s1_ssa[i]];
        if (p.ops[i].kind != OP_COPY) p.ops[i].s2 = col[ti.op_s2_ssa[i]];
    }
    for (int c = 0; c < 16; ++c) p.out_addr[c] = col[ti.out_ssa[c]];
    return true;
}

// Helper: Given an SSA op list + preferred physical colors, repair any interval collisions & emit ConcreteProg
struct SsaNode {
    uint8_t kind;
    int old_vid;
    int s1_vid;
    int s2_vid;
    uint8_t pref_addr;
};

bool realize_ssa_with_repair(
    const uint8_t in_pref[32],
    const std::vector<SsaNode>& nodes,
    const int out_old_vid[16],
    int max_a,
    Rng& rng,
    ConcreteProg& out_prog
) {
    const int M = static_cast<int>(nodes.size());
    if (M < 64 || M > MAX_OPS) return false;
    const int nV = 32 + M;

    int vid_remap[MAX_VALS + 16];
    std::fill(std::begin(vid_remap), std::end(vid_remap), -1);
    for (int u = 0; u < 32; ++u) vid_remap[u] = u;
    for (int i = 0; i < M; ++i) vid_remap[nodes[i].old_vid] = 32 + i;

    int s1_new[MAX_OPS], s2_new[MAX_OPS];
    int b_iv[MAX_VALS], last_r[MAX_VALS];
    uint8_t col[MAX_VALS];

    for (int u = 0; u < 32; ++u) {
        b_iv[u] = 0;
        last_r[u] = 1;
        col[u] = in_pref[u];
    }
    for (int i = 0; i < M; ++i) {
        int vd = 32 + i;
        b_iv[vd] = i + 1;
        last_r[vd] = i + 2;
        col[vd] = nodes[i].pref_addr;

        int v1 = vid_remap[nodes[i].s1_vid];
        if (v1 < 0 || v1 >= vd) return false;
        s1_new[i] = v1;
        last_r[v1] = std::max(last_r[v1], i + 1);

        if (nodes[i].kind != OP_COPY) {
            int v2 = vid_remap[nodes[i].s2_vid];
            if (v2 < 0 || v2 >= vd) return false;
            s2_new[i] = v2;
            last_r[v2] = std::max(last_r[v2], i + 1);
        } else {
            s2_new[i] = -1;
        }
    }

    int out_new[16];
    for (int c = 0; c < 16; ++c) {
        int vo = vid_remap[out_old_vid[c]];
        if (vo < 32 || vo >= nV) return false;
        out_new[c] = vo;
        last_r[vo] = M + 1;
    }

    // Sweep gaps g = 1 .. M + 1; track used addresses and recolor any colliding interval!
    uint64_t gap_used[MAX_OPS + 2] = {0};
    int order[MAX_VALS];
    std::iota(order, order + nV, 0);
    // Assign inputs first (so 32 inputs keep their homes whenever possible), then by birth
    for (int idx = 0; idx < nV; ++idx) {
        int v = order[idx];
        uint8_t a = col[v];
        bool ok = (a >= 1 && a <= max_a);
        if (ok) {
            for (int g = b_iv[v] + 1; g <= last_r[v]; ++g) {
                if (gap_used[g] & (1ULL << a)) { ok = false; break; }
            }
        }
        if (!ok) {
            uint64_t forbidden = 0;
            for (int g = b_iv[v] + 1; g <= last_r[v]; ++g) forbidden |= gap_used[g];
            uint8_t cands[64];
            int nc = 0;
            int lim_a = std::max(max_a, 42);
            for (int cand_a = 1; cand_a <= lim_a; ++cand_a) {
                if (!(forbidden & (1ULL << cand_a))) cands[nc++] = static_cast<uint8_t>(cand_a);
            }
            if (nc == 0) return false;
            a = (nc > 1 && rng.bounded(4) == 0) ? cands[rng.bounded(std::min(nc, 3))] : cands[0];
            col[v] = a;
        }
        for (int g = b_iv[v] + 1; g <= last_r[v]; ++g) {
            gap_used[g] |= (1ULL << a);
        }
    }

    out_prog.n_ops = M;
    for (int u = 0; u < 32; ++u) out_prog.in_addr[u] = col[u];
    for (int i = 0; i < M; ++i) {
        out_prog.ops[i].kind = nodes[i].kind;
        out_prog.ops[i].dst = col[32 + i];
        out_prog.ops[i].s1 = col[s1_new[i]];
        out_prog.ops[i].s2 = (nodes[i].kind == OP_COPY) ? 0 : col[s2_new[i]];
    }
    for (int c = 0; c < 16; ++c) out_prog.out_addr[c] = col[out_new[c]];
    return true;
}

// 5. Dependency-Safe Topological Shift / Swap with Dead-Slot Collision Repair
bool mut_topo_shift(ConcreteProg& p, const TraceInfo& ti, Rng& rng, int max_a) {
    const int M = p.n_ops;
    int idx = rng.bounded(M);
    int vd = 32 + idx;

    int lo = 0;
    if (ti.op_s1_ssa[idx] >= 32) lo = std::max(lo, ti.op_s1_ssa[idx] - 32 + 1);
    if (ti.op_s2_ssa[idx] >= 32) lo = std::max(lo, ti.op_s2_ssa[idx] - 32 + 1);

    int hi = M - 1;
    for (int k = idx + 1; k < M; ++k) {
        if (ti.op_s1_ssa[k] == vd || ti.op_s2_ssa[k] == vd) {
            hi = std::min(hi, k - 1);
            break;
        }
    }
    if (lo >= hi) return false;

    int new_idx = idx;
    if (rng.bounded(4) < 3) {
        int delta = rng.range(-6, 6);
        if (delta == 0) delta = (idx > lo) ? -1 : 1;
        new_idx = std::clamp(idx + delta, lo, hi);
    } else {
        new_idx = rng.range(lo, hi);
    }
    if (new_idx == idx) return false;

    std::vector<SsaNode> nodes(M);
    for (int i = 0; i < M; ++i) {
        nodes[i] = SsaNode{p.ops[i].kind, 32 + i, ti.op_s1_ssa[i], ti.op_s2_ssa[i], p.ops[i].dst};
    }
    SsaNode moved = nodes[idx];
    nodes.erase(nodes.begin() + idx);
    nodes.insert(nodes.begin() + new_idx, moved);

    ConcreteProg cand{};
    if (!realize_ssa_with_repair(p.in_addr, nodes, ti.out_ssa, max_a, rng, cand)) return false;
    p = cand;
    return true;
}

// 6. 15-Tree Associative ADD Rotation (including (2+2) balanced trees + delays)
bool mut_rotate_add_tree(ConcreteProg& p, const TraceInfo& ti, Rng& rng, int max_a) {
    int c = rng.bounded(16);
    int tree_id;
    uint32_t r = rng.bounded(10);
    if (r < 4) tree_id = 0;
    else if (r < 6) tree_id = rng.range(1, 2);
    else if (r < 8) tree_id = 3;
    else tree_id = rng.range(4, 14);

    // Strip existing ADDs (and any partial-sum copies) belonging to cell c
    std::vector<SsaNode> base;
    base.reserve(p.n_ops);
    int mul_base_pos[4] = {-1, -1, -1, -1};
    int mul_old_vid[4] = {-1, -1, -1, -1};
    uint8_t old_inter[2] = {1, 2};
    int ni = 0;
    uint8_t old_final = p.out_addr[c];
    int nm = 0;

    for (int i = 0; i < p.n_ops; ++i) {
        uint16_t st = ti.sem_tag[32 + i];
        if (is_subsum_tag(st) && subsum_cell(st) == c) {
            if (p.ops[i].kind == OP_MUL) {
                if (nm < 4) {
                    mul_base_pos[nm] = static_cast<int>(base.size());
                    mul_old_vid[nm] = 32 + i;
                    nm++;
                }
                base.push_back(SsaNode{OP_MUL, 32 + i, ti.op_s1_ssa[i], ti.op_s2_ssa[i], p.ops[i].dst});
            } else if (p.ops[i].kind == OP_ADD) {
                if (subsum_mask(st) != 15 && ni < 2) old_inter[ni++] = p.ops[i].dst;
            }
            continue;
        }
        base.push_back(SsaNode{p.ops[i].kind, 32 + i, ti.op_s1_ssa[i], ti.op_s2_ssa[i], p.ops[i].dst});
    }
    if (nm != 4) return false;

    int node_pos[6] = {mul_base_pos[0], mul_base_pos[1], mul_base_pos[2], mul_base_pos[3], -1, -1};
    int node_vid[6] = {mul_old_vid[0], mul_old_vid[1], mul_old_vid[2], mul_old_vid[3], -1, -1};
    int fresh_vid = 32 + p.n_ops;
    const TreeSpec& spec = TREES_15[tree_id];

    for (int s = 0; s < 3; ++s) {
        int u = spec.steps[s].a;
        int v = spec.steps[s].b;
        if (node_pos[u] > node_pos[v]) std::swap(u, v);
        int ins_pos = node_pos[v] + 1;
        if (rng.bounded(4) == 0 && ins_pos < static_cast<int>(base.size())) {
            ins_pos = std::min(static_cast<int>(base.size()), ins_pos + rng.range(1, 2));
        }
        int my_vid = fresh_vid++;
        uint8_t pref = (s == 2) ? old_final : old_inter[s];
        base.insert(base.begin() + ins_pos, SsaNode{OP_ADD, my_vid, node_vid[u], node_vid[v], pref});
        for (int k = 0; k < 6; ++k) {
            if (node_pos[k] >= ins_pos) node_pos[k]++;
        }
        if (s < 2) {
            node_pos[4 + s] = ins_pos;
            node_vid[4 + s] = my_vid;
        } else {
            int out_vids[16];
            for (int cc = 0; cc < 16; ++cc) out_vids[cc] = ti.out_ssa[cc];
            out_vids[c] = my_vid;
            ConcreteProg cand{};
            if (!realize_ssa_with_repair(p.in_addr, base, out_vids, max_a, rng, cand)) return false;
            p = cand;
            return true;
        }
    }
    return false;
}

// 7. Contraction-Order Swap (Same-cell MUL swap or Nearby Cross-Cell MUL swap + Tree Repair)
bool mut_contraction_swap(ConcreteProg& p, const TraceInfo& ti, Rng& rng, int max_a) {
    int mul_idxs[64];
    int nm = 0;
    for (int i = 0; i < p.n_ops; ++i)
        if (p.ops[i].kind == OP_MUL && nm < 64) mul_idxs[nm++] = i;
    if (nm != 64) return false;

    int a = rng.bounded(64);
    int b = std::clamp(a + rng.range(-10, 10), 0, 63);
    if (a == b) b = (a + 1) & 63;
    int i1 = mul_idxs[a], i2 = mul_idxs[b];
    if (i1 > i2) std::swap(i1, i2);

    // Ensure i2's operands are already born before i1!
    if (ti.op_s1_ssa[i2] >= 32 + i1 || ti.op_s2_ssa[i2] >= 32 + i1) return false;

    int c1 = subsum_cell(ti.sem_tag[32 + i1]);
    int c2 = subsum_cell(ti.sem_tag[32 + i2]);

    std::vector<SsaNode> base;
    base.reserve(p.n_ops);
    for (int i = 0; i < p.n_ops; ++i) {
        uint16_t st = ti.sem_tag[32 + i];
        if (is_subsum_tag(st) && (subsum_cell(st) == c1 || subsum_cell(st) == c2) && p.ops[i].kind != OP_MUL) {
            continue; // strip ADDs of c1 and c2
        }
        int src_i = (i == i1) ? i2 : ((i == i2) ? i1 : i);
        base.push_back(SsaNode{
            p.ops[src_i].kind,
            32 + src_i,
            ti.op_s1_ssa[src_i],
            ti.op_s2_ssa[src_i],
            p.ops[i].dst
        });
    }

    int out_vids[16];
    for (int cc = 0; cc < 16; ++cc) out_vids[cc] = ti.out_ssa[cc];
    int fresh_vid = 32 + p.n_ops;

    int cells[2] = {c1, c2};
    int ncells = (c1 == c2) ? 1 : 2;
    for (int ci = 0; ci < ncells; ++ci) {
        int c = cells[ci];
        int mpos[6] = {-1, -1, -1, -1, -1, -1};
        int mvid[6] = {-1, -1, -1, -1, -1, -1};
        int cnt = 0;
        for (int idx = 0; idx < static_cast<int>(base.size()); ++idx) {
            if (base[idx].kind == OP_MUL && subsum_cell(ti.sem_tag[base[idx].old_vid]) == c) {
                if (cnt < 4) {
                    mpos[cnt] = idx;
                    mvid[cnt] = base[idx].old_vid;
                    cnt++;
                }
            }
        }
        if (cnt != 4) return false;
        int tid = (rng.bounded(3) == 0) ? 0 : 3;
        const TreeSpec& spec = TREES_15[tid];
        for (int s = 0; s < 3; ++s) {
            int u = spec.steps[s].a, v = spec.steps[s].b;
            if (mpos[u] > mpos[v]) std::swap(u, v);
            int ins = mpos[v] + 1;
            int my_vid = fresh_vid++;
            uint8_t pref = (s == 2) ? p.out_addr[c] : 1;
            base.insert(base.begin() + ins, SsaNode{OP_ADD, my_vid, mvid[u], mvid[v], pref});
            for (int k = 0; k < 6; ++k)
                if (mpos[k] >= ins) mpos[k]++;
            if (s < 2) {
                mpos[4 + s] = ins;
                mvid[4 + s] = my_vid;
            } else {
                out_vids[c] = my_vid;
            }
        }
    }

    ConcreteProg cand{};
    if (!realize_ssa_with_repair(p.in_addr, base, out_vids, max_a, rng, cand)) return false;
    p = cand;
    return true;
}

uint64_t structural_signature(const ConcreteProg& p, const TraceInfo& ti) {
    uint64_t h = 0x9e3779b97f4a7c15ULL ^ (static_cast<uint64_t>(p.n_ops) << 16) ^ static_cast<uint64_t>(ti.n_copies);
    for (int i = 0; i < p.n_ops; ++i) {
        uint64_t v = (static_cast<uint64_t>(p.ops[i].kind) << 32) |
                     (static_cast<uint64_t>(ti.sem_tag[32 + i]) << 12) |
                     (static_cast<uint64_t>(ti.op_s1_ssa[i] + 1) << 40) |
                     (static_cast<uint64_t>(ti.op_s2_ssa[i] + 1) << 52);
        h ^= v + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    }
    return h;
}

int count_balanced_trees_concrete(const ConcreteProg& p, const TraceInfo& ti) {
    int bal = 0;
    for (int c = 0; c < 16; ++c) {
        int first_p2 = 0;
        bool has_a = false, has_b = false;
        for (int i = 0; i < p.n_ops; ++i) {
            uint16_t st = ti.sem_tag[32 + i];
            if (p.ops[i].kind == OP_ADD && is_subsum_tag(st) && subsum_cell(st) == c) {
                int m = subsum_mask(st);
                if (__builtin_popcount(static_cast<unsigned>(m)) == 2) {
                    if (!has_a) { has_a = true; first_p2 = m; }
                    else if (m != first_p2) { has_b = true; }
                }
            }
        }
        if (has_a && has_b) bal++;
    }
    return bal;
}

// ============================================================================
// Main Multi-Threaded C++20 Dynamic-Copy SA Engine
// ============================================================================
// Exchange two windows that each stage a value and use it in multiple products.
bool exchange_staged_windows(const ConcreteProg& p, const TraceInfo& ti, Rng& rng, int* order) {
    struct Stage { int first; int last; int consumers; unsigned cells; };
    Stage stages[MAX_OPS]{};
    int eligible[MAX_OPS], count = 0;
    for (int k = 0; k < p.n_ops; ++k) {
        if (p.ops[k].kind != OP_MUL) continue;
        for (int v : {ti.op_s1_ssa[k], ti.op_s2_ssa[k]}) {
            const int source = v - 32;
            if (source < 0 || p.ops[source].kind != OP_COPY) continue;
            auto& stage = stages[source];
            stage.first = source;
            stage.last = k + 1;
            ++stage.consumers;
            stage.cells |= 1U << subsum_cell(ti.sem_tag[k + 32]);
        }
    }
    for (int k = 0; k < p.n_ops; ++k)
        if (stages[k].consumers >= 2 && stages[k].last - k <= 18)
            eligible[count++] = k;
    if (count < 2) return false;
    const auto first = stages[eligible[rng.bounded(count)]];
    int partners[MAX_OPS], partner_count = 0;
    for (int i = 0; i < count; ++i) {
        const auto second = stages[eligible[i]];
        const int gap = std::max(first.first - second.last, second.first - first.last);
        if (gap >= 0 && gap <= 12 && first.cells != second.cells)
            partners[partner_count++] = eligible[i];
    }
    if (!partner_count) return false;
    auto a = first, b = stages[partners[rng.bounded(partner_count)]];
    if (a.first > b.first) std::swap(a, b);
    const auto include_add = [&](Stage& stage, int bound) {
        const int product = stage.last + 31;
        if (stage.last < bound && p.ops[stage.last].kind == OP_ADD &&
            (ti.op_s1_ssa[stage.last] == product || ti.op_s2_ssa[stage.last] == product))
            ++stage.last;
    };
    include_add(a, b.first);
    include_add(b, p.n_ops);

    int* out = order + a.first;
    const auto append = [&](int begin, int end) {
        for (int k = begin; k < end; ++k) *out++ = k;
    };
    append(b.first, b.last);
    append(a.last, b.first);
    append(a.first, a.last);
    return true;
}


// Rotate a short frontier around a copy and one or two of its product readers.
// A reader may migrate to a different overlapping replica during semantic replay.
bool rotate_copy_frontier(const ConcreteProg& p, const TraceInfo& ti, Rng& rng, int* order, int mode, int* touched) {
    struct Frontier { int copy; int products[4]; int count; };
    Frontier stages[MAX_OPS]{};
    int eligible[MAX_OPS], count = 0;
    for (int k = 0; k < p.n_ops; ++k) {
        if (p.ops[k].kind != OP_COPY || !is_input_tag(ti.sem_tag[32 + k])) continue;
        auto& stage = stages[k];
        stage.copy = k;
        const int tag = ti.sem_tag[32 + k];
        for (int j = std::max(0, k - 9); j < std::min(p.n_ops, k + 19); ++j) {
            if (p.ops[j].kind != OP_MUL) continue;
            if (ti.sem_tag[ti.op_s1_ssa[j]] == tag || ti.sem_tag[ti.op_s2_ssa[j]] == tag)
                if (stage.count < 4) stage.products[stage.count++] = j;
        }
        if (stage.count > 0) eligible[count++] = k;
    }
    if (!count) return false;
    int chosen_stage = eligible[rng.bounded(count)];
    if (mode >= 17) {
        int overlaps[MAX_OPS], n_overlaps = 0;
        for (int i = 0; i < count; ++i) {
            const int copy = eligible[i];
            const int source = ti.op_s1_ssa[copy];
            if (ti.last_read[source] > copy + 1)
                overlaps[n_overlaps++] = copy;
        }
        if (n_overlaps && rng.bounded(4) != 0)
            chosen_stage = overlaps[rng.bounded(n_overlaps)];
    }
    const auto& stage = stages[chosen_stage];
    touched[0] = ti.sem_tag[32 + stage.copy];
    const int product = stage.products[rng.bounded(stage.count)];
    const int sign = rng.bounded(2) ? 1 : -1;
    const auto slide = [&](int old, int target) {
        int pos = static_cast<int>(std::find(order, order + p.n_ops, old) - order);
        target = std::clamp(target, 0, p.n_ops - 1);
        if (target < pos) std::rotate(order + target, order + pos, order + pos + 1);
        if (target > pos) std::rotate(order + pos, order + pos + 1, order + target + 1);
    };
    if (mode >= 13) {
        int partners[MAX_OPS], partner_count = 0;
        const int product_tag = ti.sem_tag[32 + product];
        for (int i = 0; i < count; ++i) {
            const auto& other = stages[eligible[i]];
            if (ti.sem_tag[32 + other.copy] == ti.sem_tag[32 + stage.copy]) continue;
            if (std::abs(stage.copy - other.copy) > ((mode == 13 || mode == 17) ? 12 : 28)) continue;
            for (int j = 0; j < other.count; ++j) {
                const int other_product = other.products[j];
                const int other_tag = ti.sem_tag[32 + other_product];
                if (other_product != product &&
                    (subsum_mask(product_tag) == subsum_mask(other_tag) ||
                     subsum_cell(product_tag) == subsum_cell(other_tag))) {
                    partners[partner_count++] = eligible[i];
                    break;
                }
            }
        }
        if (!partner_count) return false;
        const auto& other = stages[partners[rng.bounded(partner_count)]];
        int other_product = -1;
        for (int j = 0; j < other.count; ++j) {
            const int k = other.products[j];
            if (k == product) continue;
            const int tag = ti.sem_tag[32 + k];
            if (subsum_mask(product_tag) == subsum_mask(tag) ||
                subsum_cell(product_tag) == subsum_cell(tag)) {
                other_product = k;
                break;
            }
        }
        touched[1] = ti.sem_tag[32 + other.copy];
        const int reach = mode == 13 || mode == 15 || mode == 17 ? 3 : 7;
        slide(product, product + sign * rng.range(1, reach));
        slide(other_product, other_product - sign * rng.range(1, reach));
        slide(stage.copy, stage.copy + sign * rng.range(1, reach));
        slide(other.copy, other.copy - sign * rng.range(1, reach));
        return order[stage.copy] != stage.copy && order[product] != product &&
               order[other.copy] != other.copy && order[other_product] != other_product;
    }
    slide(product, product + sign * rng.range(1, mode == 11 ? 4 : 8));
    if (mode == 12 && stage.count > 1) {
        const int other = stage.products[rng.bounded(stage.count)];
        if (other != product) slide(other, other + sign * rng.range(1, 5));
    }
    slide(stage.copy, stage.copy + sign * rng.range(1, mode == 11 ? 4 : 8));
    return order[stage.copy] != stage.copy && order[product] != product;
}


// Preserve unaffected SSA edges while sampling routes for the staged input tags.
bool replay_frontier_ssa(ConcreteProg& p, const TraceInfo& ti, Rng& rng,
                         const int* order, const int* touched, int mode) {
    int positions[MAX_VALS]{};
    std::fill(positions, positions + 32, -1);
    for (int k = 0; k < p.n_ops; ++k) positions[32 + order[k]] = k;
    int aliases[2][MAX_VALS], counts[2]{};
    for (int v = 0; v < ti.nV; ++v)
        for (int i = 0; i < 2; ++i)
            if (touched[i] == ti.sem_tag[v]) aliases[i][counts[i]++] = v;

    std::vector<SsaNode> nodes;
    nodes.reserve(p.n_ops);
    for (int k = 0; k < p.n_ops; ++k) {
        const int old = order[k];
        const auto& op = p.ops[old];
        const auto route = [&](int original) {
            if (original < 0) return original;
            const int tag = ti.sem_tag[original];
            const bool original_ready = positions[original] < k;
            const int i = tag == touched[0] ? 0 : tag == touched[1] ? 1 : -1;
            if (i < 0 || (original_ready && rng.bounded(mode == 15 ? 8 : 4) != 0))
                return original_ready ? original : -2;
            int ready[MAX_VALS], count = 0;
            for (int j = 0; j < counts[i]; ++j) {
                const int v = aliases[i][j];
                if (positions[v] < k) ready[count++] = v;
            }
            if (!count) return -2;
            int selected = ready[rng.bounded(count)];
            if (mode >= 16 && count > 1) {
                const int sampled = ready[rng.bounded(count)];
                if (ADDR_COST[ti.phys_addr[sampled]] < ADDR_COST[ti.phys_addr[selected]])
                    selected = sampled;
            }
            return selected;
        };
        const int a = route(ti.op_s1_ssa[old]), b = route(ti.op_s2_ssa[old]);
        if (a < 0 || b == -2) return false;
        nodes.push_back({op.kind, old + 32, a, b, op.dst});
    }
    ConcreteProg out{};
    if (!realize_ssa_with_repair(p.in_addr, nodes, ti.out_ssa, 44, rng, out)) return false;
    p = out;
    prune_dead_copies_concrete(p);
    return true;
}

// Move a contiguous chunk and replay the original semantic operands on physical cells.
bool mut_semantic_block(ConcreteProg& p, const TraceInfo& ti, Rng& rng, int mode) {
    const bool local = mode >= 4;
    const bool guided = mode >= 6;
    const bool shared_cell = mode == 8;
    int order[MAX_OPS];
    const int n = p.n_ops;
    std::iota(order, order + n, 0);
    if (mode >= 11 && rng.bounded(4) != 0) {
        int touched[] = {-1, -1};
        if (!rotate_copy_frontier(p, ti, rng, order, mode, touched)) return false;
        if (mode >= 15 && rng.bounded(4) != 0)
            return replay_frontier_ssa(p, ti, rng, order, touched, mode);
    } else if (mode >= 9 && mode <= 10 && rng.bounded(3) != 0) {
        if (!exchange_staged_windows(p, ti, rng, order)) return false;
    } else {
        struct Bundle { int copy; int product; int add; int cell; int cost; };
        Bundle bundles[128];
        int count = 0;
        int first_add[MAX_OPS];
        int reduction_cost[16]{};
        std::fill(first_add, first_add + n, -1);
        for (int k = 0; k < n; ++k) {
            if (p.ops[k].kind != OP_ADD) continue;
            reduction_cost[subsum_cell(ti.sem_tag[k + 32])] +=
                ADDR_COST[p.ops[k].s1] + ADDR_COST[p.ops[k].s2];
            for (int v : {ti.op_s1_ssa[k], ti.op_s2_ssa[k]})
                if (v >= 32 && p.ops[v - 32].kind == OP_MUL) first_add[v - 32] = k;
        }
        for (int k = 0; k < n; ++k) {
            if (p.ops[k].kind != OP_MUL || first_add[k] < 0) continue;
            int add = first_add[k];
            for (int v : {ti.op_s1_ssa[k], ti.op_s2_ssa[k]}) {
                const int copy = v - 32;
                if (copy >= 0 && p.ops[copy].kind == OP_COPY) {
                    const int cell = subsum_cell(ti.sem_tag[k + 32]);
                    const int pressure = shared_cell ? reduction_cost[cell]
                        : (ADDR_COST[p.ops[add].s1] + ADDR_COST[p.ops[add].s2]);
                    bundles[count++] = {copy, k, add, cell, pressure};
                }
            }
        }
        if (!count) return false;
        Bundle a = bundles[rng.bounded(count)];
        Bundle sampled = bundles[rng.bounded(count)];
        if (sampled.cost > a.cost) a = sampled;
        if (shared_cell) {
            sampled = bundles[rng.bounded(count)];
            if (sampled.cost > a.cost) a = sampled;
        }
        int partner[128], partners = 0;
        for (int i = 0; i < count; ++i) {
            const auto b = bundles[i];
            if (a.cell != b.cell && a.copy != b.copy && std::abs(a.product - b.product) <= (local ? 12 : 18)
                && (!shared_cell || ADDR_COST[p.ops[a.copy].dst] == ADDR_COST[p.ops[b.copy].dst]))
                partner[partners++] = i;
        }
        if (!partners) return false;
        Bundle b = bundles[partner[rng.bounded(partners)]];
        const auto slide = [&](int old, int target) {
            const int pos = std::find(order, order + n, old) - order;
            target = std::clamp(target, 0, n - 1);
            if (target < pos) std::rotate(order + target, order + pos, order + pos + 1);
            if (target > pos) std::rotate(order + pos, order + pos + 1, order + target + 1);
        };
        // Pull the competing products towards each other's windows, then move both
        // staging instructions. Optionally carry the two dependent additions.
        if (a.product > b.product) std::swap(a, b);
        if (!local && rng.bounded(3) == 0) {
            std::swap(order[a.product], order[b.product]);
        } else {
            int reach = std::min(guided ? 4 : local ? 2 : 7, b.product - a.product);
            int direction = guided ? (a.cost >= b.cost ? 1 : -1)
                                   : (local && rng.bounded(2) == 0 ? -1 : 1);
            slide(a.product, a.product + direction * rng.range(1, reach));
            slide(b.product, b.product - direction * rng.range(1, reach));
        }
        if (!local && rng.bounded(2) == 0) {
            slide(a.add, a.add + rng.range(-4, 5));
            slide(b.add, b.add + rng.range(-4, 5));
        }
        for (const auto bundle : {a, b}) {
            const int product_pos = std::find(order, order + n, bundle.product) - order;
            const int radius = local ? 2 : 6;
            int target = bundle.copy + rng.range(-radius, radius);
            if (guided) {
                // Keep most of the prior copy-to-product spacing while following the moved consumer.
                target += product_pos - bundle.product;
            }
            if (shared_cell) {
                const auto pos = [&](int old) {
                    return static_cast<int>(std::find(order, order + n, old) - order);
                };
                const int copy_vid = 32 + bundle.copy;
                int earliest_reader = product_pos;
                for (int k = bundle.copy + 1; k < n; ++k) {
                    if (ti.op_s1_ssa[k] == copy_vid || ti.op_s2_ssa[k] == copy_vid)
                        earliest_reader = std::min(earliest_reader, pos(k));
                }
                int source = ti.op_s1_ssa[bundle.copy] - 32;
                const int first_slot = source < 0 ? 0 : pos(source) + 1;
                if (first_slot >= earliest_reader) return false;
                target = std::clamp(target, first_slot, earliest_reader - 1);
            }
            slide(bundle.copy, std::max(0, std::min(product_pos - 1, target)));
        }
        for (const auto bundle : {a, b})
            if (order[bundle.copy] == bundle.copy || order[bundle.product] == bundle.product)
                return false;
    }

    const bool preserve_route = local && (mode < 11 || rng.bounded(2) == 0);
    int pending[MAX_TAGS]{};
    uint64_t replicas[MAX_TAGS]{};
    uint16_t memory[64]{};
    for (int u = 0; u < 32; ++u) {
        int addr = p.in_addr[u], tag = tag_input(u);
        memory[addr] = tag;
        replicas[tag] = 1ULL << addr;
    }
    for (int k = 0; k < n; ++k) {
        ++pending[ti.sem_tag[ti.op_s1_ssa[k]]];
        if (p.ops[k].kind != OP_COPY) ++pending[ti.sem_tag[ti.op_s2_ssa[k]]];
    }
    for (int c = 0; c < 16; ++c) ++pending[tag_subsum(c, 15)];

    ConcreteProg out = p;
    for (int k = 0; k < n; ++k) {
        const int old = order[k];
        const auto original = p.ops[old];
        const int lhs = ti.sem_tag[ti.op_s1_ssa[old]];
        const int rhs = original.kind == OP_COPY ? 0 : ti.sem_tag[ti.op_s2_ssa[old]];
        const int tag = ti.sem_tag[32 + old];
        if (!replicas[lhs] || (rhs && !replicas[rhs])) return false;
        const auto choose = [&](int a, int t) {
            const int cheapest = std::countr_zero(replicas[t]);
            const bool original_available = replicas[t] & (1ULL << a);
            return original_available && (preserve_route || ADDR_COST[a] == ADDR_COST[cheapest]) ? a : cheapest;
        };
        const int src1 = choose(original.s1, lhs), src2 = rhs ? choose(original.s2, rhs) : 0;
        --pending[lhs];
        if (rhs) --pending[rhs];
        const auto safe = [&](int addr) {
            int old_tag = memory[addr];
            return old_tag == tag || !pending[old_tag] || std::popcount(replicas[old_tag]) > 1;
        };
        int dst = original.dst;
        if (mode >= 14 && (!safe(dst) || (k != old && rng.bounded(8) == 0))) {
            int best_penalty = INF_COST;
            for (int a = 1; a <= 44; ++a) {
                if (!safe(a)) continue;
                const int displaced = memory[a];
                const uint64_t alternatives = replicas[displaced] & ~(1ULL << a);
                int penalty = 2 * ADDR_COST[a] + (a != original.dst ? 2 : 0);
                if (displaced != tag && pending[displaced] && alternatives) {
                    const int next = std::countr_zero(alternatives);
                    penalty += (1 + pending[displaced]) *
                        std::max(0, int(ADDR_COST[next]) - int(ADDR_COST[a]));
                }
                if (penalty < best_penalty) {
                    best_penalty = penalty;
                    dst = a;
                }
            }
            if (best_penalty == INF_COST) return false;
        } else if (!safe(dst)) {
            dst = 1;
            while (dst <= 44 && !safe(dst)) ++dst;
            if (dst > 44) return false;
        }
        replicas[memory[dst]] &= ~(1ULL << dst);
        memory[dst] = tag;
        replicas[tag] |= 1ULL << dst;
        out.ops[k] = PhysOp{original.kind, static_cast<uint8_t>(dst),
                            static_cast<uint8_t>(src1), static_cast<uint8_t>(src2)};
    }
    for (int c = 0; c < 16; ++c) {
        const auto ws = replicas[tag_subsum(c, 15)];
        if (!ws) return false;
        out.out_addr[c] = static_cast<uint8_t>(std::countr_zero(ws));
    }
    p = out;
    return true;
}

// Reroute a contiguous group of readers through one new stage, or coalesce a stage
// and repair all conflicting intervals together.
bool mut_restage(ConcreteProg& p, const TraceInfo& ti, Rng& rng) {
    const int n = p.n_ops;
    const bool insert = p.n_ops < MAX_OPS && ti.n_copies < MAX_COPIES && rng.bounded(2);
    std::vector<SsaNode> nodes;
    nodes.reserve(n + 1);
    int outputs[16];
    std::copy(ti.out_ssa, ti.out_ssa + 16, outputs);
    for (int k = 0; k < n; ++k)
        nodes.push_back({p.ops[k].kind, k + 32, ti.op_s1_ssa[k], ti.op_s2_ssa[k], p.ops[k].dst});

    if (insert) {
        int eligible[MAX_VALS], count = 0;
        for (int v = 0; v < ti.nV; ++v) {
            if (ti.nreads[v] >= 2 && ADDR_COST[ti.phys_addr[v]] >= 2)
                eligible[count++] = v;
        }
        if (!count) return false;
        const int source = eligible[rng.bounded(count)];
        int uses[MAX_OPS], used = 0;
        for (int k = ti.birth[source]; k < n; ++k)
            if (nodes[k].s1_vid == source || nodes[k].s2_vid == source) uses[used++] = k;
        if (used < 2) return false;
        const int first = rng.range(0, used - 2), last = rng.range(first + 1, used - 1);
        const int at = rng.range(std::max(ti.birth[source], uses[first] - 8), uses[first]);
        const int staged = 32 + n;
        for (int j = first; j <= last; ++j) {
            auto& node = nodes[uses[j]];
            if (node.s1_vid == source) node.s1_vid = staged;
            if (node.s2_vid == source) node.s2_vid = staged;
        }
        nodes.insert(nodes.begin() + at,
                     {OP_COPY, staged, source, -1, static_cast<uint8_t>(rng.range(1, 4))});
    } else {
        int copies[MAX_OPS], count = 0;
        for (int k = 0; k < n; ++k)
            if (nodes[k].kind == OP_COPY) copies[count++] = k;
        if (!count) return false;
        const int k = copies[rng.bounded(count)], dest = nodes[k].old_vid, source = nodes[k].s1_vid;
        for (int j = k + 1; j < n; ++j) {
            if (nodes[j].s1_vid == dest) nodes[j].s1_vid = source;
            if (nodes[j].s2_vid == dest) nodes[j].s2_vid = source;
        }
        for (int& out : outputs) if (out == dest) out = source;
        nodes.erase(nodes.begin() + k);
    }
    ConcreteProg realized{};
    if (!realize_ssa_with_repair(p.in_addr, nodes, outputs, 44, rng, realized)) return false;
    p = realized;
    return true;
}

bool propose(ConcreteProg& p, const TraceInfo& trace, Rng& rng, int mode, bool& coupled) {
    int move = rng.bounded(100);
    if (mode >= 3 && move >= 85) return mut_restage(p, trace, rng);
    const int paired_rate = mode == 2 ? 28 : mode >= 6 ? 33 : 18;
    if (mode >= 2 && move < paired_rate) {
        coupled = mut_semantic_block(p, trace, rng, mode);
        return coupled;
    }
    if (mode >= 2) move = (move - paired_rate) * 100 / ((mode == 2 ? 100 : 85) - paired_rate);
    int max_addr = rng.bounded(5) ? 44 : 36;
    if (move < 23) return mut_recolor_def(p, trace, rng, max_addr);
    if (move < 45) return mut_kempe_ssa(p, trace, rng, max_addr);
    if (move < 68) return mut_topo_shift(p, trace, rng, max_addr);
    if (move < 80) return mut_insert_copy(p, trace, rng, max_addr);
    if (move < 91) return mut_delete_copy(p, trace, rng, max_addr);
    if (move < 99 || mode == 0) return mut_rotate_add_tree(p, trace, rng, max_addr);
    return mut_contraction_swap(p, trace, rng, max_addr);
}

int main(int argc, char** argv) {
    if (argc != 6) return 2;
    const std::string raw = read_text_file(argv[1]);
    const auto initial = parse_concrete_ir(raw);
    const int initial_cost = score_4x4_exact(raw);
    int cost = eval_and_verify_classical(initial);
    ConcreteProg current = initial, best = initial;
    TraceInfo trace;
    if (cost != initial_cost || !build_trace_info(current, trace)) return 3;
    const uint64_t seed_sig = structural_signature(initial, trace);
    std::cout << "seed cost=" << cost << " ops=" << current.n_ops
              << " copies=" << trace.n_copies << std::endl;
    Rng rng(std::stoull(argv[2]));
    const int mode = std::stoi(argv[5]);
    const auto start = std::chrono::steady_clock::now();
    const double limit = std::stod(argv[3]);
    const auto elapsed = [&]() {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    };
    int best_cost = cost, distinct_cost = INF_COST;
    uint64_t neutral_coupled = 0, valid_coupled = 0, uphill = 0, checked = 0, valid = 0, accepted = 0, neutral_compounds = 0;
    int min_copies = trace.n_copies, max_copies = trace.n_copies;
    std::unordered_set<uint64_t> saved;
    std::map<int, size_t> pool_sizes;
    std::unordered_set<uint64_t> saved_frontier;
    std::array<int, 8> frontier_counts{};
    for (uint64_t step = 0; ; ++step) {
        if ((step & 1023) == 0 && elapsed() >= limit) break;
        const auto phase = step % 180000;
        if (phase == 0 && (mode < 6 || step % 720000 == 0 || cost > best_cost + 9)) {
            current = best;
            cost = best_cost;
            build_trace_info(current, trace);
        }
        double temperature = phase < 45000 ? 0.0 :
            (mode == 2 ? 0.9 : mode == 4 ? 0.8 : mode == 5 ? 1.7 : mode == 6 || mode == 8 ? 1.1 : 1.35) * (180000 - phase) / 135000.0;
        auto candidate = current;
        TraceInfo next_trace = trace;
        int next_cost = cost;
        const int depth = rng.bounded(7) == 0 ? rng.range(2, 5) : 1;
        int successful = 0;
        bool used_coupled = false;
        for (int sub = 0; sub < depth; ++sub) {
            auto proposed = candidate;
            bool coupled = false;
            if (!propose(proposed, next_trace, rng, mode, coupled)) continue;
            ++checked;
            int score = eval_and_verify_classical(proposed);
            if (score >= INF_COST) continue;
            ++valid;
            valid_coupled += coupled;
            if (mode == 10 && coupled && score > cost && score <= cost + 45 && rng.bounded(5) == 0) {
                reroute_to_cheapest_replicas(proposed);
                score = ssa_tier_repack_concrete(proposed, eval_and_verify_classical(proposed));
            }
            // Intermediate uphill steps can be canceled by later moves in the same compound.
            if (score > cost + 16) continue;
            if (!build_trace_info(proposed, next_trace)) return 4;
            candidate = proposed;
            next_cost = score;
            ++successful;
            used_coupled |= coupled;
        }
        if (!successful) continue;
        if (mode == 7 && used_coupled && next_cost > best_cost && next_cost <= best_cost + 6) {
            // Sample promising physical schedules before the annealing acceptance
            // test. Exact coloring can rescue a different set than native repacking.
            const int epoch = std::min(7, static_cast<int>(elapsed() * 8 / limit));
            if (frontier_counts[epoch] < 64 && rng.bounded(8) == 0) {
                const auto sig = structural_signature(candidate, next_trace);
                if (saved_frontier.insert(sig).second) {
                    const auto ir = emit_concrete_ir(candidate);
                    if (score_4x4_exact(ir) != next_cost) return 6;
                    std::ofstream(std::string(argv[4]) + "_frontier_" +
                                  std::to_string(saved_frontier.size()) + ".ir") << ir;
                    ++frontier_counts[epoch];
                }
            }
        }
        if (next_cost >= cost && (successful > 1 || (step & 127) == 0) &&
                next_cost <= cost + 8) {
            reroute_to_cheapest_replicas(candidate);
            next_cost = eval_and_verify_classical(candidate);
            next_cost = ssa_tier_repack_concrete(candidate, next_cost);
            if (next_cost >= INF_COST || !build_trace_info(candidate, next_trace)) return 5;
        }
        const int delta = next_cost - cost;
        if (delta > 0 && (temperature == 0 || rng.uniform01() >= std::exp(-delta / temperature))) continue;
        current = candidate;
        trace = next_trace;
        cost = next_cost;
        ++accepted;
        uphill += delta > 0;
        neutral_coupled += used_coupled && delta == 0;
        if (!delta && successful > 1) ++neutral_compounds;
        min_copies = std::min(min_copies, trace.n_copies);
        max_copies = std::max(max_copies, trace.n_copies);
        if (cost < best_cost) {
            const auto ir = emit_concrete_ir(current);
            if (score_4x4_exact(ir) != cost) return 6;
            std::ofstream(std::string(argv[4]) + ".best.ir") << ir;
            std::cout << "improved cost=" << cost << " time=" << elapsed()
                      << " valid=" << valid << " coupled=" << used_coupled << std::endl;
        }
        if (cost <= best_cost) {
            best = current;
            best_cost = cost;
        }
        if (cost > distinct_cost + 2 || cost > initial_cost + 2) continue;
        uint64_t sig = structural_signature(current, trace);
        if ((sig == seed_sig && cost >= initial_cost) || saved.count(sig)) continue;
        if (cost >= distinct_cost && pool_sizes[cost] >= 128) continue;
        const auto ir = emit_concrete_ir(current);
        if (score_4x4_exact(ir) != cost) return 6;
        if (cost < distinct_cost) {
            distinct_cost = cost;
            std::ofstream(std::string(argv[4]) + ".ir") << ir;
            std::cout << "distinct cost=" << cost << " copies=" << trace.n_copies
                      << " time=" << elapsed() << std::endl;
        }
        std::ofstream(std::string(argv[4]) + "_" + std::to_string(saved.size()) + ".ir") << ir;
        saved.insert(sig);
        ++pool_sizes[cost];
    }
    const double dt = elapsed();
    std::cout << "DONE seconds=" << dt << " checked=" << checked << " valid=" << valid
              << " valid_per_second=" << valid / dt << " accepted=" << accepted
              << " valid_coupled=" << valid_coupled << " neutral_coupled=" << neutral_coupled
              << " uphill=" << uphill << " neutral_compounds=" << neutral_compounds << " copies=" << min_copies
              << ".." << max_copies << " distinct=" << distinct_cost
              << " frontier=" << saved_frontier.size() << std::endl;
    return 0;
}
