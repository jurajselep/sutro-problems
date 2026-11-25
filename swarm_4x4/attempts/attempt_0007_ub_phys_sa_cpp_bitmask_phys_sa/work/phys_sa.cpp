// Direct Physical-Address IR Simulated Annealing + Kempe-Chain Register Swap +
// Cheapest-Surviving-Replica Routing + Contraction-Swap + (2+2) Balanced-Tree Optimizer
// Compile: g++ -O3 -march=native -std=c++20 -fopenmp phys_sa.cpp -o phys_sa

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
#include <omp.h>
#include <sstream>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace fs = std::filesystem;

static constexpr int MAX_ADDR = 62;   // fits cleanly inside uint64_t (1ULL << a, a <= 62 < 64)
static constexpr int MAX_OPS = 160;   // flat stack-allocated op buffer (zero heap contention)
static constexpr int MAX_TAGS = 288;  // 0=empty, 1..32=inputs, 32+(c<<4)+mask = subsums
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

struct Op {
    uint8_t kind;
    uint8_t dst;
    uint16_t src1_tag;
    uint16_t src2_tag;
    uint16_t out_tag;
};

struct Program {
    uint8_t input_addr[32];
    int n_ops;
    Op ops[MAX_OPS];
};

// Fast thread-local splitmix64 / xorshift64* PRNG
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
        return static_cast<uint32_t>((static_cast<__uint128_t>(next_u64()) * bound) >> 64);
    }
    inline int range(int lo, int hi_inclusive) {
        return lo + static_cast<int>(bounded(static_cast<uint32_t>(hi_inclusive - lo + 1)));
    }
    inline double uniform01() {
        return (next_u64() >> 11) * (1.0 / 9007199254740992.0);
    }
};

// All 15 associative binary reduction trees on 4 leaves {0, 1, 2, 3}.
// Node 0..3 = leaf 0..3 (sorted by MUL position in ops), 4 = result of step 0, 5 = result of step 1.
struct TreeStep {
    uint8_t a, b;
};
struct TreeSpec {
    TreeStep steps[3];
};

static constexpr TreeSpec TREES_15[15] = {
    // 3 Balanced (2+2) trees:
    {{{0, 1}, {2, 3}, {4, 5}}}, // 0: (0+1) + (2+3)
    {{{0, 2}, {1, 3}, {4, 5}}}, // 1: (0+2) + (1+3)
    {{{0, 3}, {1, 2}, {4, 5}}}, // 2: (0+3) + (1+2)
    // 12 Caterpillar / chain trees:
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

// O(1)-per-op exact forward simulator with automatic cheapest-surviving-replica routing!
inline int eval_cost(const Program& p) {
    uint64_t replicas[MAX_TAGS];
    uint16_t mem_tag[64];
    std::memset(replicas, 0, sizeof(replicas));
    std::memset(mem_tag, 0, sizeof(mem_tag));

    uint64_t in_mask = 0;
    for (int u = 0; u < 32; ++u) {
        uint8_t a = p.input_addr[u];
        uint64_t bit = (1ULL << a);
        if (a == 0 || a > MAX_ADDR || (in_mask & bit)) return INF_COST;
        in_mask |= bit;
        uint16_t t = tag_input(u);
        mem_tag[a] = t;
        replicas[t] = bit;
    }

    int cost = 0;
    const int n = p.n_ops;
    for (int i = 0; i < n; ++i) {
        const Op& op = p.ops[i];
        uint8_t d = op.dst;
        if (d == 0 || d > MAX_ADDR) return INF_COST;
        if (op.kind == OP_COPY) {
            uint64_t m1 = replicas[op.src1_tag];
            if (!m1) return INF_COST;
            int s1 = __builtin_ctzll(m1);
            cost += ADDR_COST[s1];
            uint16_t old_t = mem_tag[d];
            if (old_t) replicas[old_t] &= ~(1ULL << d);
            mem_tag[d] = op.out_tag;
            replicas[op.out_tag] |= (1ULL << d);
        } else {
            uint64_t m1 = replicas[op.src1_tag];
            uint64_t m2 = replicas[op.src2_tag];
            if (!m1 || !m2) return INF_COST;
            int s1 = __builtin_ctzll(m1);
            int s2 = __builtin_ctzll(m2);
            cost += ADDR_COST[s1] + ADDR_COST[s2];
            uint16_t old_t = mem_tag[d];
            if (old_t) replicas[old_t] &= ~(1ULL << d);
            mem_tag[d] = op.out_tag;
            replicas[op.out_tag] |= (1ULL << d);
        }
    }

    for (int c = 0; c < 16; ++c) {
        uint64_t m = replicas[tag_subsum(c, 15)];
        if (!m) return INF_COST;
        int out_a = __builtin_ctzll(m);
        cost += ADDR_COST[out_a];
    }
    return cost;
}

// Emit concrete three-address Dally v0 IR string from Program
std::string emit_ir(const Program& p) {
    uint64_t replicas[MAX_TAGS];
    uint16_t mem_tag[64];
    std::memset(replicas, 0, sizeof(replicas));
    std::memset(mem_tag, 0, sizeof(mem_tag));

    std::ostringstream oss;
    for (int u = 0; u < 32; ++u) {
        if (u) oss << ',';
        oss << static_cast<int>(p.input_addr[u]);
        uint8_t a = p.input_addr[u];
        uint16_t t = tag_input(u);
        mem_tag[a] = t;
        replicas[t] = (1ULL << a);
    }
    oss << '\n';

    for (int i = 0; i < p.n_ops; ++i) {
        const Op& op = p.ops[i];
        uint8_t d = op.dst;
        if (op.kind == OP_COPY) {
            int s1 = __builtin_ctzll(replicas[op.src1_tag]);
            oss << "copy " << static_cast<int>(d) << ',' << s1 << '\n';
        } else if (op.kind == OP_MUL) {
            int s1 = __builtin_ctzll(replicas[op.src1_tag]);
            int s2 = __builtin_ctzll(replicas[op.src2_tag]);
            oss << "mul " << static_cast<int>(d) << ',' << s1 << ',' << s2 << '\n';
        } else {
            int s1 = __builtin_ctzll(replicas[op.src1_tag]);
            int s2 = __builtin_ctzll(replicas[op.src2_tag]);
            oss << "add " << static_cast<int>(d) << ',' << s1 << ',' << s2 << '\n';
        }
        uint16_t old_t = mem_tag[d];
        if (old_t) replicas[old_t] &= ~(1ULL << d);
        mem_tag[d] = op.out_tag;
        replicas[op.out_tag] |= (1ULL << d);
    }

    for (int c = 0; c < 16; ++c) {
        if (c) oss << ',';
        int out_a = __builtin_ctzll(replicas[tag_subsum(c, 15)]);
        oss << out_a;
    }
    oss << '\n';
    return oss.str();
}

// ============================================================================
// Standalone Exact Symbolic Z[x_0..x_31] Degree-<=2 Verifier (mirrors matmul.score_4x4)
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
        return -1; // zero polynomial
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
        if (!out_set.insert(a).second) return -1; // UB gate 3: 16 distinct output addrs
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
                    if (dA + dB > 2) return -1; // degree > 2 forbidden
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

// ============================================================================
// Parse Classical 4x4 IR File into Program (SemanticOp + PhysicalDst)
// ============================================================================
Program parse_classical_ir(const std::string& ir_raw) {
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

    Program p{};
    uint16_t mem_tag[64] = {0};
    for (int u = 0; u < 32; ++u) {
        int a = input_addrs[u];
        if (a < 1 || a > MAX_ADDR) throw std::runtime_error("Input addr out of range");
        p.input_addr[u] = static_cast<uint8_t>(a);
        mem_tag[a] = tag_input(u);
    }

    p.n_ops = 0;
    for (size_t li = 1; li + 1 < lines.size(); ++li) {
        if (p.n_ops >= MAX_OPS) throw std::runtime_error("Too many ops in IR");
        const std::string& ln = lines[li];
        size_t sp = ln.find(' ');
        std::string head = ln.substr(0, sp);
        std::vector<int> oprs = split_ints_csv(ln.substr(sp + 1));
        if (head == "copy") {
            int dst = oprs[0], src = oprs[1];
            uint16_t t1 = mem_tag[src];
            if (!t1) throw std::runtime_error("copy from empty cell");
            p.ops[p.n_ops++] = Op{OP_COPY, static_cast<uint8_t>(dst), t1, 0, t1};
            mem_tag[dst] = t1;
        } else if (head == "mul") {
            int dst = oprs[0];
            int s1 = (oprs.size() == 3) ? oprs[1] : oprs[0];
            int s2 = (oprs.size() == 3) ? oprs[2] : oprs[1];
            uint16_t t1 = mem_tag[s1], t2 = mem_tag[s2];
            if (!is_input_tag(t1) || !is_input_tag(t2))
                throw std::runtime_error("non-classical mul operand");
            int u1 = t1 - 1, u2 = t2 - 1;
            if (u1 >= 16 && u2 < 16) {
                std::swap(u1, u2);
                std::swap(t1, t2);
            }
            if (!(u1 < 16 && u2 >= 16)) throw std::runtime_error("mul inputs not A * B");
            int i = u1 / 4, k1 = u1 % 4;
            int k2 = (u2 - 16) / 4, j = (u2 - 16) % 4;
            if (k1 != k2) throw std::runtime_error("mul k mismatch");
            uint16_t out_t = tag_subsum(4 * i + j, 1 << k1);
            p.ops[p.n_ops++] = Op{OP_MUL, static_cast<uint8_t>(dst), t1, t2, out_t};
            mem_tag[dst] = out_t;
        } else if (head == "add") {
            int dst = oprs[0];
            int s1 = (oprs.size() == 3) ? oprs[1] : oprs[0];
            int s2 = (oprs.size() == 3) ? oprs[2] : oprs[1];
            uint16_t t1 = mem_tag[s1], t2 = mem_tag[s2];
            if (!is_subsum_tag(t1) || !is_subsum_tag(t2))
                throw std::runtime_error("non-classical add operand");
            int c1 = subsum_cell(t1), m1 = subsum_mask(t1);
            int c2 = subsum_cell(t2), m2 = subsum_mask(t2);
            if (c1 != c2 || (m1 & m2) != 0)
                throw std::runtime_error("add cell/mask mismatch");
            uint16_t out_t = tag_subsum(c1, m1 | m2);
            p.ops[p.n_ops++] = Op{OP_ADD, static_cast<uint8_t>(dst), t1, t2, out_t};
            mem_tag[dst] = out_t;
        } else {
            throw std::runtime_error("Unsupported op in classical parser: " + head);
        }
    }

    for (int c = 0; c < 16; ++c) {
        if (mem_tag[output_addrs[c]] != tag_subsum(c, 15))
            throw std::runtime_error("Output tag mismatch at exit");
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
// Fast In-C++ Dead-Copy Pruning & SSA Exact Per-Tier (2t-1) Repacker
// ============================================================================
void prune_dead_copies(Program& p) {
    while (true) {
        uint64_t replicas[MAX_TAGS];
        uint16_t mem_tag[64];
        int mem_ssa[64];
        int nreads[32 + MAX_OPS] = {0};
        std::memset(replicas, 0, sizeof(replicas));
        std::memset(mem_tag, 0, sizeof(mem_tag));
        std::memset(mem_ssa, -1, sizeof(mem_ssa));

        for (int u = 0; u < 32; ++u) {
            uint8_t a = p.input_addr[u];
            uint16_t t = tag_input(u);
            mem_tag[a] = t;
            mem_ssa[a] = u;
            replicas[t] = (1ULL << a);
        }
        bool ok = true;
        for (int i = 0; i < p.n_ops; ++i) {
            const Op& op = p.ops[i];
            if (op.kind == OP_COPY) {
                uint64_t m1 = replicas[op.src1_tag];
                if (!m1) { ok = false; break; }
                int s1 = __builtin_ctzll(m1);
                nreads[mem_ssa[s1]]++;
            } else {
                uint64_t m1 = replicas[op.src1_tag];
                uint64_t m2 = replicas[op.src2_tag];
                if (!m1 || !m2) { ok = false; break; }
                nreads[mem_ssa[__builtin_ctzll(m1)]]++;
                nreads[mem_ssa[__builtin_ctzll(m2)]]++;
            }
            uint8_t d = op.dst;
            uint16_t old_t = mem_tag[d];
            if (old_t) replicas[old_t] &= ~(1ULL << d);
            mem_tag[d] = op.out_tag;
            mem_ssa[d] = 32 + i;
            replicas[op.out_tag] |= (1ULL << d);
        }
        if (!ok) return;
        for (int c = 0; c < 16; ++c) {
            uint64_t m = replicas[tag_subsum(c, 15)];
            if (!m) return;
            nreads[mem_ssa[__builtin_ctzll(m)]]++;
        }

        int write_idx = 0;
        bool removed = false;
        for (int i = 0; i < p.n_ops; ++i) {
            if (p.ops[i].kind == OP_COPY && nreads[32 + i] == 0) {
                removed = true;
                continue;
            }
            p.ops[write_idx++] = p.ops[i];
        }
        p.n_ops = write_idx;
        if (!removed) break;
    }
}

// Fast exact per-tier (2*t - 1) local multi-swap/3-cycle repacker + birth-order interval coloring
int ssa_tier_repack(Program& p) {
    int orig_cost = eval_cost(p);
    if (orig_cost >= INF_COST) return orig_cost;

    Program cand = p;
    prune_dead_copies(cand);

    const int M = cand.n_ops;
    const int nV = 32 + M;
    int birth[32 + MAX_OPS];
    int last_read[32 + MAX_OPS];
    int nreads[32 + MAX_OPS];
    uint8_t tier[32 + MAX_OPS];

    for (int v = 0; v < nV; ++v) {
        birth[v] = (v < 32) ? -1 : (v - 32);
        last_read[v] = -1;
        nreads[v] = 0;
    }

    {
        uint64_t replicas[MAX_TAGS];
        uint16_t mem_tag[64];
        int mem_ssa[64];
        std::memset(replicas, 0, sizeof(replicas));
        std::memset(mem_tag, 0, sizeof(mem_tag));
        std::memset(mem_ssa, -1, sizeof(mem_ssa));

        for (int u = 0; u < 32; ++u) {
            uint8_t a = cand.input_addr[u];
            tier[u] = ADDR_COST[a];
            uint16_t t = tag_input(u);
            mem_tag[a] = t;
            mem_ssa[a] = u;
            replicas[t] = (1ULL << a);
        }
        for (int i = 0; i < M; ++i) {
            const Op& op = cand.ops[i];
            tier[32 + i] = ADDR_COST[op.dst];
            int s1 = __builtin_ctzll(replicas[op.src1_tag]);
            int v1 = mem_ssa[s1];
            last_read[v1] = i;
            nreads[v1]++;
            if (op.kind != OP_COPY) {
                int s2 = __builtin_ctzll(replicas[op.src2_tag]);
                int v2 = mem_ssa[s2];
                last_read[v2] = i;
                nreads[v2]++;
            }
            uint8_t d = op.dst;
            uint16_t old_t = mem_tag[d];
            if (old_t) replicas[old_t] &= ~(1ULL << d);
            mem_tag[d] = op.out_tag;
            mem_ssa[d] = 32 + i;
            replicas[op.out_tag] |= (1ULL << d);
        }
        for (int c = 0; c < 16; ++c) {
            int out_a = __builtin_ctzll(replicas[tag_subsum(c, 15)]);
            int vo = mem_ssa[out_a];
            last_read[vo] = M;
            nreads[vo]++;
        }
    }

    for (int v = 0; v < nV; ++v) {
        if (last_read[v] <= birth[v] || tier[v] < 1 || tier[v] > 8) return orig_cost;
    }

    // Build gap_load[g][t] for g in 0..M, t in 1..8
    uint8_t load[MAX_OPS + 2][9];
    std::memset(load, 0, sizeof(load));
    for (int v = 0; v < nV; ++v) {
        uint8_t tv = tier[v];
        for (int g = birth[v] + 1; g <= last_read[v]; ++g) {
            load[g][tv]++;
        }
    }
    static constexpr int TIER_CAP[9] = {0, 1, 3, 5, 7, 9, 11, 13, 15};
    // Note: if original coloring violated per-tier cap (impossible when tier == ADDR_COST[addr]), abort
    for (int g = 0; g <= M; ++g)
        for (int t = 1; t <= 8; ++t)
            if (load[g][t] > TIER_CAP[t]) return orig_cost;

    int order[32 + MAX_OPS];
    std::iota(order, order + nV, 0);
    std::sort(order, order + nV, [&](int a, int b) { return nreads[a] > nreads[b]; });

    auto can_add = [&](int v, int tk) -> bool {
        int cap = TIER_CAP[tk];
        for (int g = birth[v] + 1; g <= last_read[v]; ++g)
            if (load[g][tk] >= cap) return false;
        return true;
    };
    auto apply_move = [&](int v, int old_t, int new_t) {
        for (int g = birth[v] + 1; g <= last_read[v]; ++g) {
            load[g][old_t]--;
            load[g][new_t]++;
        }
        tier[v] = static_cast<uint8_t>(new_t);
    };

    bool improved = true;
    int passes = 0;
    while (improved && passes++ < 6) {
        improved = false;
        // 1) Direct tier drops
        for (int idx = 0; idx < nV; ++idx) {
            int v = order[idx];
            int tv = tier[v];
            for (int tk = 1; tk < tv; ++tk) {
                if (can_add(v, tk)) {
                    apply_move(v, tv, tk);
                    improved = true;
                    break;
                }
            }
        }
        // 2) Pairwise tier swaps (u in lower tier, v in higher tier, nreads[v] > nreads[u])
        for (int i = 0; i < nV; ++i) {
            int v = order[i]; // higher nreads
            int tv = tier[v];
            if (tv <= 1) continue;
            int bv = birth[v] + 1, dv = last_read[v];
            for (int j = nV - 1; j > i; --j) {
                int u = order[j]; // lower nreads
                if (nreads[u] >= nreads[v]) continue;
                int tu = tier[u];
                if (tu >= tv) continue;
                int bu = birth[u] + 1, du = last_read[u];
                // Check if v fits in tu after removing u, and u fits in tv after removing v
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
                    for (int g = bu; g <= du; ++g) load[g][tu]--;
                    for (int g = bv; g <= dv; ++g) load[g][tv]--;
                    for (int g = bv; g <= dv; ++g) load[g][tu]++;
                    for (int g = bu; g <= du; ++g) load[g][tv]++;
                    tier[v] = static_cast<uint8_t>(tu);
                    tier[u] = static_cast<uint8_t>(tv);
                    tv = tu;
                    improved = true;
                    if (tv <= 1) break;
                }
            }
        }
        // 3) 1-vs-2 split swap: drop v (high nreads) from tv to tu = tv - 1 by evicting up to 2 disjoint intervals u1, u2 in tu
        for (int i = 0; i < nV; ++i) {
            int v = order[i];
            int tv = tier[v];
            if (tv <= 2 || nreads[v] < 3) continue;
            int tu = tv - 1;
            int bv = birth[v] + 1, dv = last_read[v];
            int cap_u = TIER_CAP[tu], cap_v = TIER_CAP[tv];
            // Collect overloaded gaps in tu within [bv, dv]
            int ov_lo = M + 1, ov_hi = -1;
            for (int g = bv; g <= dv; ++g) {
                if (load[g][tu] >= cap_u) {
                    if (g < ov_lo) ov_lo = g;
                    if (g > ov_hi) ov_hi = g;
                }
            }
            if (ov_lo > ov_hi) continue;
            // Try pairs u1, u2 in tier tu with du1 < bu2 and nreads[u1] + nreads[u2] < nreads[v]
            bool done_v = false;
            for (int a = nV - 1; a >= 0 && !done_v; --a) {
                int u1 = order[a];
                if (tier[u1] != tu || nreads[u1] >= nreads[v] - 1) continue;
                int bu1 = birth[u1] + 1, du1 = last_read[u1];
                if (bu1 > ov_lo || du1 < ov_lo) continue;
                for (int b = nV - 1; b >= 0; --b) {
                    int u2 = order[b];
                    if (u2 == u1 || tier[u2] != tu) continue;
                    if (nreads[u1] + nreads[u2] >= nreads[v]) continue;
                    int bu2 = birth[u2] + 1, du2 = last_read[u2];
                    if (du1 >= bu2) continue; // disjoint so they never add +2 at same gap in tv!
                    if (du2 < ov_hi) continue;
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
                        apply_move(u1, tu, tv);
                        apply_move(u2, tu, tv);
                        apply_move(v, tv, tu);
                        improved = true;
                        done_v = true;
                        break;
                    }
                }
            }
        }
    }

    // Greedy left-edge interval coloring within each tier t in 1..8
    uint8_t new_addr[32 + MAX_OPS] = {0};
    for (int t = 1; t <= 8; ++t) {
        int members[32 + MAX_OPS];
        int nm = 0;
        for (int v = 0; v < nV; ++v)
            if (tier[v] == t) members[nm++] = v;
        if (nm == 0) continue;
        std::sort(members, members + nm, [&](int a, int b) {
            if (birth[a] != birth[b]) return birth[a] < birth[b];
            return last_read[a] < last_read[b];
        });
        int cap = TIER_CAP[t];
        int base_addr = (t - 1) * (t - 1) + 1;
        int free_after[16];
        for (int c = 0; c < cap; ++c) free_after[c] = -2;
        for (int idx = 0; idx < nm; ++idx) {
            int v = members[idx];
            int chosen = -1;
            for (int c = 0; c < cap; ++c) {
                if (free_after[c] <= birth[v]) {
                    chosen = c;
                    break;
                }
            }
            if (chosen < 0 || base_addr + chosen > MAX_ADDR) return orig_cost;
            free_after[chosen] = last_read[v];
            new_addr[v] = static_cast<uint8_t>(base_addr + chosen);
        }
    }

    for (int u = 0; u < 32; ++u) cand.input_addr[u] = new_addr[u];
    for (int i = 0; i < M; ++i) cand.ops[i].dst = new_addr[32 + i];

    int new_cost = eval_cost(cand);
    if (new_cost <= orig_cost) {
        p = cand;
        return new_cost;
    }
    return orig_cost;
}

// ============================================================================
// Rich Physical-IR Mutation Operators
// ============================================================================

static inline uint8_t sample_biased_addr(Rng& rng, int max_a) {
    uint32_t r = rng.bounded(100);
    if (r < 25) return static_cast<uint8_t>(1);
    if (r < 52) return static_cast<uint8_t>(rng.range(2, 4));
    if (r < 72) return static_cast<uint8_t>(rng.range(5, 9));
    if (r < 85) return static_cast<uint8_t>(rng.range(10, 16));
    return static_cast<uint8_t>(rng.range(17, max_a));
}

// Move A1: Change dst of 1 (or 2 coupled) instructions
bool mut_op_dst(Program& p, Rng& rng, int max_a) {
    if (p.n_ops == 0) return false;
    int idx = rng.range(0, p.n_ops - 1);
    uint8_t old_d = p.ops[idx].dst;
    uint8_t new_d;
    if (p.ops[idx].kind == OP_ADD && subsum_mask(p.ops[idx].out_tag) == 15) {
        new_d = (rng.bounded(3) == 0) ? static_cast<uint8_t>(rng.range(1, 16))
                                      : static_cast<uint8_t>(rng.range(1, max_a));
    } else if (p.ops[idx].kind == OP_COPY) {
        new_d = (rng.bounded(2) == 0) ? static_cast<uint8_t>(rng.range(1, 9))
                                      : static_cast<uint8_t>(rng.range(10, max_a));
    } else {
        new_d = sample_biased_addr(rng, max_a);
    }
    if (new_d == old_d) new_d = static_cast<uint8_t>((old_d % max_a) + 1);
    p.ops[idx].dst = new_d;
    return true;
}

// Move A2 & A3: Kempe-chain window register swap (a <-> b) or 3-cycle (a -> b -> c -> a) on [t1, t2]
bool mut_kempe_window(Program& p, Rng& rng, int max_a) {
    int a = rng.range(1, max_a);
    int b = rng.range(1, max_a);
    if (a == b) b = (a % max_a) + 1;

    int t1, t2;
    uint32_t mode = rng.bounded(10);
    if (mode < 3) {
        t1 = -1;
        t2 = p.n_ops - 1; // global register exchange
    } else if (mode < 5) {
        t1 = -1;
        t2 = rng.range(0, p.n_ops - 1); // prefix including input_addr
    } else if (mode < 7) {
        t1 = rng.range(0, p.n_ops - 1);
        t2 = p.n_ops - 1; // suffix to exit
    } else {
        t1 = rng.range(0, p.n_ops - 1);
        t2 = std::min(p.n_ops - 1, t1 + rng.range(2, 45));
    }

    if (rng.bounded(4) == 0) {
        // 3-cycle register rotation a -> b -> c -> a!
        int c = rng.range(1, max_a);
        if (c == a || c == b) return false;
        if (t1 == -1) {
            for (int u = 0; u < 32; ++u) {
                if (p.input_addr[u] == a) p.input_addr[u] = static_cast<uint8_t>(b);
                else if (p.input_addr[u] == b) p.input_addr[u] = static_cast<uint8_t>(c);
                else if (p.input_addr[u] == c) p.input_addr[u] = static_cast<uint8_t>(a);
            }
        }
        for (int t = std::max(0, t1); t <= t2; ++t) {
            if (p.ops[t].dst == a) p.ops[t].dst = static_cast<uint8_t>(b);
            else if (p.ops[t].dst == b) p.ops[t].dst = static_cast<uint8_t>(c);
            else if (p.ops[t].dst == c) p.ops[t].dst = static_cast<uint8_t>(a);
        }
        return true;
    }

    if (t1 == -1) {
        for (int u = 0; u < 32; ++u) {
            if (p.input_addr[u] == a) p.input_addr[u] = static_cast<uint8_t>(b);
            else if (p.input_addr[u] == b) p.input_addr[u] = static_cast<uint8_t>(a);
        }
    }
    for (int t = std::max(0, t1); t <= t2; ++t) {
        if (p.ops[t].dst == a) p.ops[t].dst = static_cast<uint8_t>(b);
        else if (p.ops[t].dst == b) p.ops[t].dst = static_cast<uint8_t>(a);
    }
    return true;
}

// Move A4: Input home swap or relocation into an initially-free address
bool mut_input_home(Program& p, Rng& rng, int max_a) {
    if (rng.bounded(2) == 0) {
        int u1 = rng.bounded(32);
        int u2 = rng.bounded(32);
        if (u1 == u2) return false;
        std::swap(p.input_addr[u1], p.input_addr[u2]);
        return true;
    } else {
        uint64_t used = 0;
        for (int u = 0; u < 32; ++u) used |= (1ULL << p.input_addr[u]);
        uint8_t free_addrs[32];
        int nf = 0;
        for (int a = 1; a <= max_a; ++a)
            if (!(used & (1ULL << a))) free_addrs[nf++] = static_cast<uint8_t>(a);
        if (nf == 0) return false;
        int u = rng.bounded(32);
        uint8_t old_a = p.input_addr[u];
        uint8_t new_a = free_addrs[rng.bounded(nf)];
        p.input_addr[u] = new_a;
        // Optionally swap old_a <-> new_a in early copies so evacuations adjust cleanly
        if (rng.bounded(2) == 0) {
            int lim = std::min(p.n_ops, rng.range(2, 20));
            for (int t = 0; t < lim; ++t) {
                if (p.ops[t].dst == new_a) p.ops[t].dst = old_a;
                else if (p.ops[t].dst == old_a) p.ops[t].dst = new_a;
            }
        }
        return true;
    }
}

// Move B1: Smart Copy Insertion (staging into scratchpad 1..4/9, early input evacuation, or multi-hop relay)
bool mut_insert_copy(Program& p, Rng& rng, int max_a) {
    if (p.n_ops >= 146) return false;
    uint32_t mode = rng.bounded(10);
    int pos = 0;
    uint16_t tag = 0;
    uint8_t dst = 1;

    if (mode < 5) {
        // Stage an input right before one of its MULs into 1..4 (or 5..9 relay)
        int mul_indices[64];
        int nm = 0;
        for (int i = 0; i < p.n_ops; ++i)
            if (p.ops[i].kind == OP_MUL) mul_indices[nm++] = i;
        if (nm == 0) return false;
        pos = mul_indices[rng.bounded(nm)];
        tag = (rng.bounded(2) == 0) ? p.ops[pos].src1_tag : p.ops[pos].src2_tag;
        dst = (rng.bounded(4) < 3) ? static_cast<uint8_t>(rng.range(1, 4))
                                   : static_cast<uint8_t>(rng.range(5, 9));
    } else if (mode < 8) {
        // Early input evacuation: pick an input currently starting in 1..9 and copy to 17..max_a
        int low_u[32];
        int nl = 0;
        for (int u = 0; u < 32; ++u)
            if (p.input_addr[u] <= 12) low_u[nl++] = u;
        int u = (nl > 0) ? low_u[rng.bounded(nl)] : static_cast<int>(rng.bounded(32));
        tag = tag_input(u);
        pos = rng.range(0, std::min(p.n_ops, 30));
        dst = static_cast<uint8_t>(rng.range(17, max_a));
    } else {
        // General relay / subsum evacuation
        pos = rng.range(0, p.n_ops - 1);
        tag = (rng.bounded(2) == 0) ? p.ops[pos].src1_tag : p.ops[pos].out_tag;
        if (!tag) tag = tag_input(rng.bounded(32));
        if (pos == p.n_ops - 1 || p.ops[pos].out_tag == tag) pos = std::min(p.n_ops, pos + 1);
        dst = sample_biased_addr(rng, max_a);
    }

    for (int i = p.n_ops; i > pos; --i) p.ops[i] = p.ops[i - 1];
    p.ops[pos] = Op{OP_COPY, dst, tag, 0, tag};
    p.n_ops++;
    return true;
}

// Move B2: Delete an existing COPY (or retarget an existing COPY's tag/dst)
bool mut_delete_or_retarget_copy(Program& p, Rng& rng, int max_a) {
    int copy_idx[MAX_OPS];
    int nc = 0;
    for (int i = 0; i < p.n_ops; ++i)
        if (p.ops[i].kind == OP_COPY) copy_idx[nc++] = i;
    if (nc == 0) return false;
    int idx = copy_idx[rng.bounded(nc)];

    if (rng.bounded(3) < 2) {
        // Delete COPY; if it was an early evacuation to an initially-empty slot, optionally move input home there!
        Op victim = p.ops[idx];
        for (int i = idx; i + 1 < p.n_ops; ++i) p.ops[i] = p.ops[i + 1];
        p.n_ops--;
        if (idx < 10 && is_input_tag(victim.src1_tag) && rng.bounded(2) == 0) {
            int u = victim.src1_tag - 1;
            uint64_t used = 0;
            for (int k = 0; k < 32; ++k) used |= (1ULL << p.input_addr[k]);
            if (!(used & (1ULL << victim.dst))) {
                p.input_addr[u] = victim.dst;
            }
        }
        return true;
    } else {
        // Retarget COPY to stage a nearby MUL's input
        int search_hi = std::min(p.n_ops - 1, idx + 6);
        for (int t = idx + 1; t <= search_hi; ++t) {
            if (p.ops[t].kind == OP_MUL) {
                uint16_t nt = (rng.bounded(2) == 0) ? p.ops[t].src1_tag : p.ops[t].src2_tag;
                p.ops[idx].src1_tag = nt;
                p.ops[idx].out_tag = nt;
                if (rng.bounded(2) == 0) p.ops[idx].dst = sample_biased_addr(rng, max_a);
                return true;
            }
        }
        return false;
    }
}

// Move B3: Atomic Input Home Capture Toggle (swap high input into 1..9 + insert early evacuation copy!)
bool mut_toggle_home_capture(Program& p, Rng& rng, int max_a) {
    if (p.n_ops >= 146) return false;
    uint64_t used = 0;
    for (int u = 0; u < 32; ++u) used |= (1ULL << p.input_addr[u]);

    uint8_t free_addrs[32];
    int nf = 0;
    for (int a = 10; a <= max_a; ++a)
        if (!(used & (1ULL << a))) free_addrs[nf++] = static_cast<uint8_t>(a);
    if (nf == 0) return false;

    int hi_u[32], lo_u[32];
    int nhi = 0, nlo = 0;
    for (int u = 0; u < 32; ++u) {
        if (p.input_addr[u] >= 10) hi_u[nhi++] = u;
        if (p.input_addr[u] <= 9) lo_u[nlo++] = u;
    }
    if (nhi == 0 || nlo == 0) return false;

    int u_cap = hi_u[rng.bounded(nhi)];
    int u_vic = lo_u[rng.bounded(nlo)];
    uint8_t a_evac = free_addrs[rng.bounded(nf)];

    // Swap their home slots so u_cap starts in a cheap 1..9 slot!
    std::swap(p.input_addr[u_cap], p.input_addr[u_vic]);

    // Find first read of u_cap (or t=0) and insert evacuation copy to a_evac right after it!
    uint16_t t_cap = tag_input(u_cap);
    int first_use = 0;
    for (int i = 0; i < p.n_ops; ++i) {
        if (p.ops[i].src1_tag == t_cap || p.ops[i].src2_tag == t_cap) {
            first_use = i + 1;
            break;
        }
    }
    int pos = (rng.bounded(2) == 0) ? 0 : std::min(p.n_ops, first_use);
    for (int i = p.n_ops; i > pos; --i) p.ops[i] = p.ops[i - 1];
    p.ops[pos] = Op{OP_COPY, a_evac, t_cap, 0, t_cap};
    p.n_ops++;
    return true;
}

// Helper: Rebuild the 3 OP_ADD instructions of output cell c in 0..15 according to tree_id in 0..14
bool rebuild_reduction_tree_for_cell(Program& p, int c, int tree_id, Rng& rng, int max_a,
                                     bool use_safe_scratch = false) {
    uint8_t old_final_dst = 1;
    uint8_t old_inter_dst[2] = {2, 3};
    int ni = 0;

    // Remove existing OP_ADDs of cell c (and any rare intermediate subsum copies of c)
    int w = 0;
    for (int i = 0; i < p.n_ops; ++i) {
        const Op& op = p.ops[i];
        if (op.kind == OP_ADD && subsum_cell(op.out_tag) == c) {
            if (subsum_mask(op.out_tag) == 15) {
                old_final_dst = op.dst;
            } else if (ni < 2) {
                old_inter_dst[ni++] = op.dst;
            }
            continue;
        }
        if (op.kind == OP_COPY && is_subsum_tag(op.out_tag) && subsum_cell(op.out_tag) == c &&
            subsum_mask(op.out_tag) != 15) {
            continue;
        }
        p.ops[w++] = op;
    }
    p.n_ops = w;
    if (p.n_ops + 3 > MAX_OPS) return false;

    uint64_t all_used = 0;
    if (use_safe_scratch) {
        for (int u = 0; u < 32; ++u) all_used |= (1ULL << p.input_addr[u]);
        for (int i = 0; i < p.n_ops; ++i) all_used |= (1ULL << p.ops[i].dst);
    }
    auto alloc_safe_scratch = [&]() -> uint8_t {
        for (int a = 38; a <= MAX_ADDR; ++a) {
            if (!(all_used & (1ULL << a))) {
                all_used |= (1ULL << a);
                return static_cast<uint8_t>(a);
            }
        }
        for (int a = 1; a <= MAX_ADDR; ++a) {
            if (!(all_used & (1ULL << a))) {
                all_used |= (1ULL << a);
                return static_cast<uint8_t>(a);
            }
        }
        return 0;
    };

    // Locate the 4 OP_MUL leaves of cell c in chronological order
    int node_pos[6] = {-1, -1, -1, -1, -1, -1};
    int node_mask[6] = {0, 0, 0, 0, 0, 0};
    int nm = 0;
    for (int i = 0; i < p.n_ops; ++i) {
        if (p.ops[i].kind == OP_MUL && subsum_cell(p.ops[i].out_tag) == c) {
            if (nm < 4) {
                node_pos[nm] = i;
                node_mask[nm] = subsum_mask(p.ops[i].out_tag);
                nm++;
            }
        }
    }
    if (nm != 4) return false;

    const TreeSpec& spec = TREES_15[tree_id];

    auto pick_surviving_reg = [&](int t_start, int t_end, uint8_t preferred) -> uint8_t {
        uint64_t clobbered = 0;
        for (int t = t_start + 1; t <= t_end && t < p.n_ops; ++t) {
            clobbered |= (1ULL << p.ops[t].dst);
        }
        if (use_safe_scratch) {
            uint8_t sc = alloc_safe_scratch();
            if (sc) return sc;
        }
        if (preferred >= 1 && preferred <= max_a && !(clobbered & (1ULL << preferred)) &&
            rng.bounded(3) > 0) {
            return preferred;
        }
        uint8_t cands_lo[16], cands_hi[48];
        int nlo = 0, nhi = 0;
        for (int a = 1; a <= std::min(16, max_a); ++a)
            if (!(clobbered & (1ULL << a))) cands_lo[nlo++] = static_cast<uint8_t>(a);
        for (int a = 17; a <= max_a; ++a)
            if (!(clobbered & (1ULL << a))) cands_hi[nhi++] = static_cast<uint8_t>(a);
        if (nlo > 0 && (nhi == 0 || rng.bounded(3) < 2)) return cands_lo[rng.bounded(nlo)];
        if (nhi > 0) return cands_hi[rng.bounded(nhi)];
        return preferred;
    };

    for (int s = 0; s < 3; ++s) {
        int u = spec.steps[s].a;
        int v = spec.steps[s].b;
        if (node_pos[u] > node_pos[v]) std::swap(u, v);
        int pos_L = node_pos[u];
        int pos_R = node_pos[v];
        if (pos_L < 0 || pos_R < 0) return false;

        int ins_pos = pos_R + 1;
        if (!use_safe_scratch && rng.bounded(4) == 0 && ins_pos < p.n_ops) {
            int delay = rng.range(1, 3);
            ins_pos = std::min(p.n_ops, ins_pos + delay);
        }

        // Ensure node u and node v survive until ins_pos!
        if (use_safe_scratch) {
            uint64_t clob_L = 0;
            for (int t = pos_L + 1; t < ins_pos; ++t) clob_L |= (1ULL << p.ops[t].dst);
            if ((clob_L & (1ULL << p.ops[pos_L].dst)) || p.ops[pos_L].dst == 1) {
                uint8_t sc = alloc_safe_scratch();
                if (sc) p.ops[pos_L].dst = sc;
            }
            if (ins_pos > pos_R + 1) {
                uint8_t sc = alloc_safe_scratch();
                if (sc) p.ops[pos_R].dst = sc;
            }
        } else {
            p.ops[pos_L].dst = pick_surviving_reg(pos_L, ins_pos - 1, p.ops[pos_L].dst);
            if (ins_pos > pos_R + 1) {
                p.ops[pos_R].dst = pick_surviving_reg(pos_R, ins_pos - 1, p.ops[pos_R].dst);
            }
        }

        int out_m = node_mask[u] | node_mask[v];
        uint8_t dst = 1;
        if (s == 2) {
            if (use_safe_scratch) {
                uint64_t clob_exit = 0;
                for (int t = ins_pos; t < p.n_ops; ++t) clob_exit |= (1ULL << p.ops[t].dst);
                if (clob_exit & (1ULL << old_final_dst)) {
                    uint8_t sc = alloc_safe_scratch();
                    dst = sc ? sc : old_final_dst;
                } else {
                    dst = old_final_dst;
                }
            } else {
                dst = (rng.bounded(5) < 4) ? old_final_dst : static_cast<uint8_t>(rng.range(1, max_a));
            }
        } else if (use_safe_scratch) {
            uint8_t sc = alloc_safe_scratch();
            dst = sc ? sc : old_inter_dst[std::min(s, 1)];
        } else {
            bool immediate_consume = false;
            if (s == 1 && (spec.steps[2].a == 5 || spec.steps[2].b == 5)) {
                int other = (spec.steps[2].a == 5) ? spec.steps[2].b : spec.steps[2].a;
                if (node_pos[other] >= 0 && node_pos[other] < ins_pos) immediate_consume = true;
            }
            if (immediate_consume) {
                dst = (rng.bounded(4) < 3) ? static_cast<uint8_t>(1) : static_cast<uint8_t>(rng.range(1, 4));
            } else {
                uint8_t pref = (s < ni) ? old_inter_dst[s] : p.ops[pos_L].dst;
                if (pref == 1 && rng.bounded(2) == 0) pref = static_cast<uint8_t>(rng.range(2, 9));
                dst = pref;
            }
        }

        for (int i = p.n_ops; i > ins_pos; --i) p.ops[i] = p.ops[i - 1];
        p.ops[ins_pos] = Op{
            OP_ADD,
            dst,
            tag_subsum(c, node_mask[u]),
            tag_subsum(c, node_mask[v]),
            tag_subsum(c, out_m)
        };
        p.n_ops++;

        for (int k = 0; k < 6; ++k) {
            if (node_pos[k] >= ins_pos) node_pos[k]++;
        }
        if (s < 2) {
            node_pos[4 + s] = ins_pos;
            node_mask[4 + s] = out_m;
        }
    }
    return true;
}

// Move C1: Rewrite 1 (or 2) output cells' reduction trees among all 15 trees (strong bias to (2+2)!)
bool mut_rewrite_tree(Program& p, Rng& rng, int max_a, bool use_safe_scratch = false) {
    int c = rng.bounded(16);
    int tree_id;
    uint32_t r = rng.bounded(10);
    if (r < 4) tree_id = 0;                        // canonical time-ordered (2+2): (0+1)+(2+3)
    else if (r < 6) tree_id = rng.range(1, 2);     // other (2+2) trees
    else if (r < 8) tree_id = 3;                   // canonical forward chain (((0+1)+2)+3)
    else tree_id = rng.range(4, 14);               // late-burst & out-of-order chains
    if (!rebuild_reduction_tree_for_cell(p, c, tree_id, rng, max_a, use_safe_scratch)) return false;
    if (rng.bounded(5) == 0) {
        int c2 = rng.bounded(16);
        if (c2 != c) {
            int tid2 = (rng.bounded(2) == 0) ? 0 : rng.range(0, 14);
            rebuild_reduction_tree_for_cell(p, c2, tid2, rng, max_a, use_safe_scratch);
        }
    }
    return true;
}

// Move D1: Slide a single op OR a coupled 2-op (mul, immediate consumer add) pair!
bool mut_slide_op(Program& p, Rng& rng) {
    if (p.n_ops < 3) return false;
    int i = rng.range(0, p.n_ops - 1);

    // Check if ops[i] and ops[i+1] form a coupled (Producer, Immediate Consumer) pair
    if (i + 1 < p.n_ops && p.ops[i].kind != OP_COPY && p.ops[i + 1].kind == OP_ADD &&
        (p.ops[i + 1].src1_tag == p.ops[i].out_tag || p.ops[i + 1].src2_tag == p.ops[i].out_tag) &&
        rng.bounded(2) == 0) {
        Op op0 = p.ops[i], op1 = p.ops[i + 1];
        int span = (rng.bounded(4) < 3) ? rng.range(-12, 12) : rng.range(-35, 35);
        int j = std::clamp(i + span, 0, p.n_ops - 2);
        if (j == i) return false;
        if (j < i) {
            for (int k = i + 1; k >= j + 2; --k) p.ops[k] = p.ops[k - 2];
        } else {
            for (int k = i; k < j; ++k) p.ops[k] = p.ops[k + 2];
        }
        p.ops[j] = op0;
        p.ops[j + 1] = op1;
        return true;
    }

    int span = (rng.bounded(4) < 3) ? rng.range(-10, 10) : rng.range(-35, 35);
    int j = std::clamp(i + span, 0, p.n_ops - 1);
    if (j == i) return false;
    Op tmp = p.ops[i];
    if (j < i) {
        for (int k = i; k > j; --k) p.ops[k] = p.ops[k - 1];
    } else {
        for (int k = i; k < j; ++k) p.ops[k] = p.ops[k + 1];
    }
    p.ops[j] = tmp;
    return true;
}

// Helper: Remap k-bit masks of cell c when c's 4 MULs stay at the same positions in ops
static void remap_cell_subsum_masks(Program& p, int c, const int old_b[4], const int new_b[4]) {
    auto remap = [&](int m) -> int {
        int res = 0;
        for (int s = 0; s < 4; ++s)
            if (m & old_b[s]) res |= new_b[s];
        return res;
    };
    for (int i = 0; i < p.n_ops; ++i) {
        Op& op = p.ops[i];
        if (op.kind == OP_ADD && subsum_cell(op.out_tag) == c) {
            int m1 = remap(subsum_mask(op.src1_tag));
            int m2 = remap(subsum_mask(op.src2_tag));
            op.src1_tag = tag_subsum(c, m1);
            op.src2_tag = tag_subsum(c, m2);
            op.out_tag = tag_subsum(c, m1 | m2);
        } else if (op.kind == OP_COPY && is_subsum_tag(op.out_tag) && subsum_cell(op.out_tag) == c) {
            int mo = remap(subsum_mask(op.out_tag));
            op.src1_tag = tag_subsum(c, mo);
            op.out_tag = tag_subsum(c, mo);
        }
    }
}

// Move D2: Contraction-Order Swap (in-place k-swap in a row, j-swap in a row, same-cell mul swap, or cross-cell mul swap!)
bool mut_contraction_swap(Program& p, Rng& rng, int max_a, bool use_safe_scratch = false) {
    uint32_t mode = rng.bounded(10);

    if (mode < 4) {
        // Same-cell k1 <-> k2 MUL swap: swaps 2 of the 4 MULs of a single output cell c (100% temporary liveness preserved!)
        int c = rng.bounded(16);
        int m_pos[4], old_b[4];
        int nm = 0;
        for (int i = 0; i < p.n_ops; ++i) {
            if (p.ops[i].kind == OP_MUL && subsum_cell(p.ops[i].out_tag) == c) {
                m_pos[nm] = i;
                old_b[nm] = subsum_mask(p.ops[i].out_tag);
                nm++;
            }
        }
        if (nm != 4) return false;
        int s1 = rng.bounded(4), s2 = rng.bounded(4);
        if (s1 == s2) s2 = (s1 + 1) & 3;
        int new_b[4] = {old_b[0], old_b[1], old_b[2], old_b[3]};
        std::swap(new_b[s1], new_b[s2]);
        std::swap(p.ops[m_pos[s1]].src1_tag, p.ops[m_pos[s2]].src1_tag);
        std::swap(p.ops[m_pos[s1]].src2_tag, p.ops[m_pos[s2]].src2_tag);
        std::swap(p.ops[m_pos[s1]].out_tag, p.ops[m_pos[s2]].out_tag);
        remap_cell_subsum_masks(p, c, old_b, new_b);
        return true;
    } else if (mode < 7) {
        // Full-row k1 <-> k2 panel swap in row r (swaps (r, j, k1) <-> (r, j, k2) across all j=0..3 + A[r,k1]/A[r,k2] copies!)
        int r = rng.bounded(4);
        int k1 = rng.bounded(4), k2 = rng.bounded(4);
        if (k1 == k2) k2 = (k1 + 1) & 3;
        uint16_t ta1 = tag_input(4 * r + k1);
        uint16_t ta2 = tag_input(4 * r + k2);

        for (int j = 0; j < 4; ++j) {
            int c = 4 * r + j;
            int m_pos[4], old_b[4];
            int nm = 0, idx1 = -1, idx2 = -1;
            for (int i = 0; i < p.n_ops; ++i) {
                if (p.ops[i].kind == OP_MUL && subsum_cell(p.ops[i].out_tag) == c) {
                    int b = subsum_mask(p.ops[i].out_tag);
                    if (b == (1 << k1)) idx1 = nm;
                    if (b == (1 << k2)) idx2 = nm;
                    m_pos[nm] = i;
                    old_b[nm] = b;
                    nm++;
                }
            }
            if (nm != 4 || idx1 < 0 || idx2 < 0) return false;
            int new_b[4] = {old_b[0], old_b[1], old_b[2], old_b[3]};
            std::swap(new_b[idx1], new_b[idx2]);
            std::swap(p.ops[m_pos[idx1]].src1_tag, p.ops[m_pos[idx2]].src1_tag);
            std::swap(p.ops[m_pos[idx1]].src2_tag, p.ops[m_pos[idx2]].src2_tag);
            std::swap(p.ops[m_pos[idx1]].out_tag, p.ops[m_pos[idx2]].out_tag);
            remap_cell_subsum_masks(p, c, old_b, new_b);
        }
        // Swap any COPY of A[r, k1] <-> A[r, k2] and optionally their home slots!
        for (int i = 0; i < p.n_ops; ++i) {
            if (p.ops[i].kind == OP_COPY) {
                if (p.ops[i].src1_tag == ta1) p.ops[i].src1_tag = p.ops[i].out_tag = ta2;
                else if (p.ops[i].src1_tag == ta2) p.ops[i].src1_tag = p.ops[i].out_tag = ta1;
            }
        }
        if (rng.bounded(2) == 0) {
            std::swap(p.input_addr[4 * r + k1], p.input_addr[4 * r + k2]);
        }
        return true;
    } else if (mode < 9) {
        // Swap two outputs c1 <-> c2 within the same row or column (swaps their 4 MULs in-place + remaps ADD cells & masks!)
        int r = rng.bounded(4);
        int j1 = rng.bounded(4), j2 = rng.bounded(4);
        if (j1 == j2) j2 = (j1 + 1) & 3;
        int c1 = 4 * r + j1, c2 = 4 * r + j2;
        if (rng.bounded(2) == 0) {
            // Same column j, two different rows r1 != r2!
            int r2 = (r + 1 + rng.bounded(3)) & 3;
            c1 = 4 * r + j1;
            c2 = 4 * r2 + j1;
        }
        int pos1[4], b1[4], pos2[4], b2[4];
        int n1 = 0, n2 = 0;
        for (int i = 0; i < p.n_ops; ++i) {
            if (p.ops[i].kind == OP_MUL) {
                int cell = subsum_cell(p.ops[i].out_tag);
                if (cell == c1) { pos1[n1] = i; b1[n1] = subsum_mask(p.ops[i].out_tag); n1++; }
                else if (cell == c2) { pos2[n2] = i; b2[n2] = subsum_mask(p.ops[i].out_tag); n2++; }
            }
        }
        if (n1 != 4 || n2 != 4) return false;
        // Swap the 4 MUL operations at pos1[0..3] with pos2[0..3] while preserving dst registers!
        int new_b_at_pos1[4], new_b_at_pos2[4];
        for (int s = 0; s < 4; ++s) {
            std::swap(p.ops[pos1[s]].src1_tag, p.ops[pos2[s]].src1_tag);
            std::swap(p.ops[pos1[s]].src2_tag, p.ops[pos2[s]].src2_tag);
            std::swap(p.ops[pos1[s]].out_tag, p.ops[pos2[s]].out_tag);
            new_b_at_pos1[s] = subsum_mask(p.ops[pos1[s]].out_tag); // now c2's masks
            new_b_at_pos2[s] = subsum_mask(p.ops[pos2[s]].out_tag); // now c1's masks
        }
        // Remap old c1 ADDs -> c2 with b1 -> new_b_at_pos1, and old c2 ADDs -> c1 with b2 -> new_b_at_pos2!
        auto remap_bits = [](int m, const int from_b[4], const int to_b[4]) -> int {
            int res = 0;
            for (int s = 0; s < 4; ++s)
                if (m & from_b[s]) res |= to_b[s];
            return res;
        };
        for (int i = 0; i < p.n_ops; ++i) {
            Op& op = p.ops[i];
            if (op.kind == OP_ADD) {
                int cell = subsum_cell(op.out_tag);
                if (cell == c1) {
                    int m1 = remap_bits(subsum_mask(op.src1_tag), b1, new_b_at_pos1);
                    int m2 = remap_bits(subsum_mask(op.src2_tag), b1, new_b_at_pos1);
                    op.src1_tag = tag_subsum(c2, m1);
                    op.src2_tag = tag_subsum(c2, m2);
                    op.out_tag = tag_subsum(c2, m1 | m2);
                } else if (cell == c2) {
                    int m1 = remap_bits(subsum_mask(op.src1_tag), b2, new_b_at_pos2);
                    int m2 = remap_bits(subsum_mask(op.src2_tag), b2, new_b_at_pos2);
                    op.src1_tag = tag_subsum(c1, m1);
                    op.src2_tag = tag_subsum(c1, m2);
                    op.out_tag = tag_subsum(c1, m1 | m2);
                }
            } else if (op.kind == OP_COPY && is_subsum_tag(op.out_tag)) {
                int cell = subsum_cell(op.out_tag);
                if (cell == c1) {
                    int mo = remap_bits(subsum_mask(op.out_tag), b1, new_b_at_pos1);
                    op.src1_tag = op.out_tag = tag_subsum(c2, mo);
                } else if (cell == c2) {
                    int mo = remap_bits(subsum_mask(op.out_tag), b2, new_b_at_pos2);
                    op.src1_tag = op.out_tag = tag_subsum(c1, mo);
                }
            }
        }
        return true;
    } else {
        // General cross-cell MUL pair swap + rebuild reduction trees of c1 and c2!
        int mul_idx[64];
        int nm = 0;
        for (int i = 0; i < p.n_ops; ++i)
            if (p.ops[i].kind == OP_MUL) mul_idx[nm++] = i;
        if (nm != 64) return false;
        int a = rng.bounded(64);
        int b = std::clamp(a + rng.range(-12, 12), 0, 63);
        if (a == b) return false;
        int i1 = mul_idx[a], i2 = mul_idx[b];
        int c1 = subsum_cell(p.ops[i1].out_tag);
        int c2 = subsum_cell(p.ops[i2].out_tag);
        std::swap(p.ops[i1].src1_tag, p.ops[i2].src1_tag);
        std::swap(p.ops[i1].src2_tag, p.ops[i2].src2_tag);
        std::swap(p.ops[i1].out_tag, p.ops[i2].out_tag);
        if (!rebuild_reduction_tree_for_cell(p, c1, (rng.bounded(2) == 0) ? 0 : 3, rng, max_a, use_safe_scratch))
            return false;
        if (c2 != c1) {
            if (!rebuild_reduction_tree_for_cell(p, c2, (rng.bounded(2) == 0) ? 0 : 3, rng, max_a, use_safe_scratch))
                return false;
        }
        return true;
    }
}

// Structural hash to keep candidate pool genuinely diverse (not just isomorphic register swaps!)
uint64_t structural_signature(const Program& p) {
    uint64_t h = 0x9e3779b97f4a7c15ULL ^ static_cast<uint64_t>(p.n_ops);
    for (int i = 0; i < p.n_ops; ++i) {
        uint64_t v = (static_cast<uint64_t>(p.ops[i].kind) << 32) |
                     (static_cast<uint64_t>(p.ops[i].out_tag) << 16) |
                     static_cast<uint64_t>(ADDR_COST[p.ops[i].dst]);
        h ^= v + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    }
    return h;
}

int count_balanced_trees(const Program& p) {
    int bal = 0;
    for (int c = 0; c < 16; ++c) {
        bool has_pop2_a = false, has_pop2_b = false;
        int first_pop2 = 0;
        for (int i = 0; i < p.n_ops; ++i) {
            if (p.ops[i].kind == OP_ADD && subsum_cell(p.ops[i].out_tag) == c) {
                int m = subsum_mask(p.ops[i].out_tag);
                if (__builtin_popcount(m) == 2) {
                    if (!has_pop2_a) { has_pop2_a = true; first_pop2 = m; }
                    else if (m != first_pop2) { has_pop2_b = true; }
                }
            }
        }
        if (has_pop2_a && has_pop2_b) bal++;
    }
    return bal;
}

// ============================================================================
// Main Multi-Threaded C++20 SA Engine + Candidate Pool Dumper
// ============================================================================
int main(int argc, char** argv) {
    double wall_limit_sec = 205.0;
    if (argc >= 2) {
        wall_limit_sec = std::atof(argv[1]);
        if (wall_limit_sec <= 1.0) wall_limit_sec = 205.0;
    }

    // Bulletproof path resolution (works regardless of compiler/execution cwd)
    fs::path work_dir;
    try {
        fs::path exe_dir = fs::canonical("/proc/self/exe").parent_path();
        if (fs::exists(exe_dir.parent_path() / "candidate" / "best_4x4.ir")) {
            work_dir = exe_dir;
        } else if (fs::exists(exe_dir / "candidate" / "best_4x4.ir")) {
            work_dir = exe_dir / "work";
        }
    } catch (...) {}
    if (work_dir.empty()) {
        fs::path fallback = "/home/mnau/Projects/sutro-problems/swarm_4x4/attempts/"
                            "attempt_0007_ub_phys_sa_cpp_bitmask_phys_sa/work";
        if (fs::exists(fallback)) {
            work_dir = fallback;
        } else {
            work_dir = fs::absolute(fs::path(__FILE__)).parent_path();
        }
    }
    fs::path attempt_dir = work_dir.parent_path();
    fs::path repo_root = attempt_dir.parent_path().parent_path().parent_path();
    fs::path sub_dir = repo_root / "matmul" / "submissions";
    fs::path cand_ir_path = attempt_dir / "candidate" / "best_4x4.ir";

    std::cout << "[phys_sa] Repo root: " << repo_root << "\n";
    std::cout << "[phys_sa] Work dir:  " << work_dir << "\n";
    std::cout << "[phys_sa] Cand IR:   " << cand_ir_path << "\n";

    struct SeedInfo {
        std::string name;
        fs::path path;
        int expected_cost;
        Program prog;
    };
    std::vector<SeedInfo> seeds = {
        {"best_667.ir", sub_dir / "best_667.ir", 667, Program{}},
        {"best_675.ir", sub_dir / "best_675.ir", 675, Program{}},
        {"best_681.ir", sub_dir / "best_681.ir", 681, Program{}},
        {"hkkk_ilp_4x4.ir", sub_dir / "hkkk_ilp_4x4.ir", 683, Program{}},
    };

    for (auto& s : seeds) {
        std::string raw = read_text_file(s.path);
        int exact_raw = score_4x4_exact(raw);
        s.prog = parse_classical_ir(raw);
        int sim_cost = eval_cost(s.prog);
        std::string re_emitted = emit_ir(s.prog);
        int exact_re = score_4x4_exact(re_emitted);
        std::cout << "[startup] " << std::setw(16) << s.name
                  << " | raw_exact=" << exact_raw
                  << " | bitmask_eval=" << sim_cost
                  << " | reemit_exact=" << exact_re
                  << " | ops=" << s.prog.n_ops
                  << " | (2+2)_trees=" << count_balanced_trees(s.prog) << "\n";
        if (exact_raw != s.expected_cost || sim_cost != s.expected_cost || exact_re != s.expected_cost) {
            std::cerr << "FATAL: Seed verification mismatch on " << s.name << "!\n";
            return 1;
        }
    }

    auto t_start = std::chrono::steady_clock::now();

    std::mutex global_mtx;
    int global_best_cost = 667;
    Program global_best_prog = seeds[0].prog;

    struct PoolEntry {
        int cost;
        uint64_t sig;
        std::string tag;
        Program prog;
    };
    std::vector<PoolEntry> pool;
    std::unordered_set<uint64_t> pool_sigs;

    auto try_record_candidate = [&](const Program& p, int cost, const std::string& origin) {
        if (cost > 669) return;
        std::lock_guard<std::mutex> lk(global_mtx);
        if (cost < global_best_cost) {
            std::string ir = emit_ir(p);
            int verified = score_4x4_exact(ir);
            if (verified == cost) {
                global_best_cost = cost;
                global_best_prog = p;
                std::cout << "\n*** [NEW GLOBAL RECORD] cost=" << cost
                          << " (verified=" << verified << ") from " << origin
                          << " | ops=" << p.n_ops
                          << " | (2+2)_trees=" << count_balanced_trees(p) << " ***\n"
                          << std::flush;
                if (cost < 667) {
                    std::ofstream ofs(cand_ir_path);
                    ofs << ir;
                    ofs.close();
                }
            } else {
                std::cerr << "WARNING: Verifier mismatch: sim=" << cost << " exact=" << verified << "\n";
                return;
            }
        }
        uint64_t sig = structural_signature(p);
        if (!pool_sigs.count(sig)) {
            if (pool.size() < 60) {
                pool_sigs.insert(sig);
                pool.push_back(PoolEntry{cost, sig, origin, p});
            } else {
                int worst_i = -1, worst_c = -1;
                for (int i = 0; i < static_cast<int>(pool.size()); ++i) {
                    if (pool[i].cost > worst_c) {
                        worst_c = pool[i].cost;
                        worst_i = i;
                    }
                }
                if (worst_i >= 0 && (cost < worst_c || (cost <= 667 && worst_c >= 668))) {
                    pool_sigs.erase(pool[worst_i].sig);
                    pool_sigs.insert(sig);
                    pool[worst_i] = PoolEntry{cost, sig, origin, p};
                }
            }
        }
    };

    try_record_candidate(seeds[0].prog, 667, "seed_best_667");

    // ------------------------------------------------------------------------
    // Phase 1: Systematic Startup Probe (All single/pair 15-tree rewrites & contraction swaps + repack)
    // ------------------------------------------------------------------------
    {
        Rng probe_rng(0x123456789abcdef0ULL);
        int single_667 = 0;
        for (size_t si = 0; si < seeds.size(); ++si) {
            for (int c = 0; c < 16; ++c) {
                for (int tid = 0; tid < 15; ++tid) {
                    Program q = seeds[si].prog;
                    if (!rebuild_reduction_tree_for_cell(q, c, tid, probe_rng, 37, /*use_safe_scratch=*/true))
                        continue;
                    int c_rep = ssa_tier_repack(q);
                    if (c_rep <= 667) single_667++;
                    if (c_rep <= 668) {
                        try_record_candidate(q, c_rep, "probe_1tree_" + seeds[si].name);
                    }
                }
            }
        }
        // Pairwise (2+2) balanced-tree sweep on best_667
        for (int c1 = 0; c1 < 16; ++c1) {
            for (int c2 = c1 + 1; c2 < 16; ++c2) {
                Program q = seeds[0].prog;
                if (!rebuild_reduction_tree_for_cell(q, c1, 0, probe_rng, 37, /*use_safe_scratch=*/true))
                    continue;
                if (!rebuild_reduction_tree_for_cell(q, c2, 0, probe_rng, 37, /*use_safe_scratch=*/true))
                    continue;
                int c_rep = ssa_tier_repack(q);
                if (c_rep <= 667) single_667++;
                if (c_rep <= 668) {
                    try_record_candidate(q, c_rep, "probe_2bal_best_667");
                }
            }
        }
        // Contraction-pair swaps around best_667 + exact repack
        int mul_idx[64], nm = 0;
        for (int i = 0; i < seeds[0].prog.n_ops; ++i)
            if (seeds[0].prog.ops[i].kind == OP_MUL) mul_idx[nm++] = i;
        for (int a = 0; a < nm; ++a) {
            for (int b = a + 1; b < std::min(nm, a + 16); ++b) {
                Program q = seeds[0].prog;
                int i1 = mul_idx[a], i2 = mul_idx[b];
                int c1 = subsum_cell(q.ops[i1].out_tag);
                int c2 = subsum_cell(q.ops[i2].out_tag);
                std::swap(q.ops[i1].src1_tag, q.ops[i2].src1_tag);
                std::swap(q.ops[i1].src2_tag, q.ops[i2].src2_tag);
                std::swap(q.ops[i1].out_tag, q.ops[i2].out_tag);
                for (int tree_choice : {0, 3}) {
                    Program q2 = q;
                    if (!rebuild_reduction_tree_for_cell(q2, c1, tree_choice, probe_rng, 37, true)) continue;
                    if (c2 != c1 && !rebuild_reduction_tree_for_cell(q2, c2, tree_choice, probe_rng, 37, true))
                        continue;
                    int c_rep = ssa_tier_repack(q2);
                    if (c_rep <= 667) single_667++;
                    if (c_rep <= 668) {
                        try_record_candidate(q2, c_rep, "probe_mulswap_best_667");
                    }
                }
            }
        }
        auto dt_probe = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
        std::cout << "[probe] Finished tree+contraction/repack probe in " << std::fixed << std::setprecision(2)
                  << dt_probe << "s | <=667 hits=" << single_667
                  << " | pool_size=" << pool.size()
                  << " | best=" << global_best_cost << "\n" << std::flush;
    }

    // ------------------------------------------------------------------------
    // Phase 2: Multi-Threaded OpenMP SA + Neutral Plateau Walk + Kempe + LNS Repack
    // ------------------------------------------------------------------------
    int num_threads = std::min(16, std::max(1, omp_get_max_threads()));
    std::cout << "[phys_sa] Launching " << num_threads << " OpenMP threads for "
              << wall_limit_sec << "s ...\n" << std::flush;

    std::atomic<uint64_t> total_evals{0};
    std::atomic<uint64_t> total_valid{0};
    std::atomic<uint64_t> total_accepted{0};
    std::atomic<uint64_t> total_neutral{0};

    #pragma omp parallel num_threads(num_threads)
    {
        int tid = omp_get_thread_num();
        Rng rng(0x600dcafe12345678ULL + static_cast<uint64_t>(tid) * 0x9e3779b97f4a7c15ULL);

        // Thread role assignment:
        //  tid 0..5  : best_667 focused (low-T SA + neutral plateau walk + max_addr=36/37 squeeze)
        //  tid 6..8  : best_667 with forced (2+2) tree & contraction LNS kicks
        //  tid 9     : best_675 seed exploration
        //  tid 10    : best_681 seed exploration
        //  tid 11+   : hkkk_ilp_4x4 / hybrid elite exploration
        int seed_idx = 0;
        if (tid == 9) seed_idx = 1;
        else if (tid == 10) seed_idx = 2;
        else if (tid >= 11) seed_idx = (tid == 11) ? 3 : 0;

        Program cur = seeds[seed_idx].prog;
        int cur_cost = eval_cost(cur);
        Program local_best = cur;
        int local_best_cost = cur_cost;

        int base_max_a = (tid % 3 == 0) ? 36 : ((seed_idx == 3) ? 40 : 37);

        uint64_t loc_evals = 0, loc_valid = 0, loc_acc = 0, loc_neut = 0;
        uint64_t step = 0;

        while (true) {
            if ((step & 4095) == 0) {
                double elapsed = std::chrono::duration<double>(
                    std::chrono::steady_clock::now() - t_start).count();
                if (elapsed >= wall_limit_sec) break;

                if (tid == 0 && (step & 262143) == 0 && step > 0) {
                    uint64_t ge = total_evals.load(std::memory_order_relaxed) + loc_evals;
                    std::lock_guard<std::mutex> lk(global_mtx);
                    std::cout << "[progress " << std::setw(5) << std::setprecision(1) << elapsed << "s]"
                              << " evals=" << (ge / 1000000.0) << "M"
                              << " (" << (ge / std::max(0.01, elapsed) / 1e6) << " M/s)"
                              << " | global_best=" << global_best_cost
                              << " | pool=" << pool.size() << "\n" << std::flush;
                }
            }
            ++step;

            // Sawtooth temperature schedule with zero-temp neutral-plateau phases!
            uint64_t cycle_pos = step % 200000;
            double temp = 0.0;
            if (cycle_pos < 35000) {
                temp = 0.0; // Pure neutral-plateau + greedy quench phase (delta <= 0 only!)
            } else {
                double frac = static_cast<double>(cycle_pos - 35000) / 165000.0;
                double t_hi = (tid < 6) ? 1.65 : 2.60;
                double t_lo = 0.12;
                temp = t_hi * std::pow(t_lo / t_hi, frac);
            }

            // Periodic repack + soft restart / LNS kick at end of each 200k cycle
            if (cycle_pos == 0 && step > 0) {
                total_evals.fetch_add(loc_evals, std::memory_order_relaxed);
                total_valid.fetch_add(loc_valid, std::memory_order_relaxed);
                total_accepted.fetch_add(loc_acc, std::memory_order_relaxed);
                total_neutral.fetch_add(loc_neut, std::memory_order_relaxed);
                loc_evals = loc_valid = loc_acc = loc_neut = 0;

                int rep = ssa_tier_repack(cur);
                if (rep <= cur_cost) {
                    cur_cost = rep;
                    if (cur_cost <= 668) {
                        try_record_candidate(cur, cur_cost, "repack_t" + std::to_string(tid));
                    }
                    if (cur_cost < local_best_cost) {
                        local_best_cost = cur_cost;
                        local_best = cur;
                    }
                }

                // Restart if drifted too far above local best, or kick from elite pool
                if (cur_cost > local_best_cost + 8) {
                    if (rng.bounded(3) == 0) {
                        std::lock_guard<std::mutex> lk(global_mtx);
                        if (!pool.empty()) {
                            const auto& pick = pool[rng.bounded(static_cast<uint32_t>(pool.size()))];
                            cur = pick.prog;
                            cur_cost = pick.cost;
                        } else {
                            cur = local_best;
                            cur_cost = local_best_cost;
                        }
                    } else {
                        cur = local_best;
                        cur_cost = local_best_cost;
                    }
                    if (tid >= 6 && tid <= 8) {
                        Program kicked = cur;
                        bool ok_k = (rng.bounded(2) == 0)
                                        ? mut_rewrite_tree(kicked, rng, 37, /*use_safe_scratch=*/true)
                                        : mut_contraction_swap(kicked, rng, 37, /*use_safe_scratch=*/true);
                        if (ok_k) {
                            int kc = ssa_tier_repack(kicked);
                            if (kc < INF_COST && kc <= cur_cost + 6) {
                                cur = kicked;
                                cur_cost = kc;
                                if (cur_cost <= 668) {
                                    try_record_candidate(cur, cur_cost, "kick_t" + std::to_string(tid));
                                }
                            }
                        }
                    }
                }
            }

            // Lightweight repack every 16,384 steps when near record (<= 673)
            if ((step & 16383) == 8192 && cur_cost <= 673) {
                int rep = ssa_tier_repack(cur);
                if (rep <= cur_cost) {
                    cur_cost = rep;
                    if (cur_cost <= 668) {
                        try_record_candidate(cur, cur_cost, "mid_repack_t" + std::to_string(tid));
                    }
                    if (cur_cost <= local_best_cost) {
                        local_best_cost = cur_cost;
                        local_best = cur;
                    }
                }
            }

            Program cand = cur;
            int max_a = (rng.bounded(4) == 0) ? 36 : base_max_a;
            bool mutated = false;
            int new_cost = INF_COST;

            // Every ~512 steps, try a conflict-free topology mutation + immediate ssa_tier_repack!
            if ((step & 511) == 255) {
                if (rng.bounded(2) == 0) {
                    mutated = mut_rewrite_tree(cand, rng, max_a, /*use_safe_scratch=*/true);
                } else {
                    mutated = mut_contraction_swap(cand, rng, max_a, /*use_safe_scratch=*/true);
                }
                if (!mutated) continue;
                ++loc_evals;
                new_cost = ssa_tier_repack(cand);
            } else {
                uint32_t mv = rng.bounded(100);
                if (mv < 26) {
                    mutated = mut_op_dst(cand, rng, max_a);
                } else if (mv < 48) {
                    mutated = mut_kempe_window(cand, rng, max_a);
                } else if (mv < 66) {
                    mutated = mut_slide_op(cand, rng);
                } else if (mv < 76) {
                    mutated = mut_input_home(cand, rng, max_a);
                } else if (mv < 84) {
                    mutated = mut_rewrite_tree(cand, rng, max_a, /*use_safe_scratch=*/false);
                } else if (mv < 91) {
                    mutated = mut_contraction_swap(cand, rng, max_a, /*use_safe_scratch=*/false);
                } else if (mv < 95) {
                    mutated = mut_insert_copy(cand, rng, max_a);
                } else if (mv < 98) {
                    mutated = mut_delete_or_retarget_copy(cand, rng, max_a);
                } else {
                    mutated = mut_toggle_home_capture(cand, rng, max_a);
                }
                if (!mutated) continue;
                ++loc_evals;
                new_cost = eval_cost(cand);
            }

            if (new_cost >= INF_COST) continue;
            ++loc_valid;

            int delta = new_cost - cur_cost;
            bool accept = false;
            if (delta <= 0) {
                accept = true; // ALWAYS accept neutral (delta == 0) and improving moves!
            } else if (temp > 0.0) {
                if (delta < 25 && rng.uniform01() < std::exp(-static_cast<double>(delta) / temp)) {
                    accept = true;
                }
            }

            if (accept) {
                ++loc_acc;
                if (delta == 0) ++loc_neut;
                cur = cand;
                cur_cost = new_cost;

                if (cur_cost <= 668) {
                    // Prune any dead copies before recording to pool
                    Program clean = cur;
                    prune_dead_copies(clean);
                    int clean_c = eval_cost(clean);
                    if (clean_c <= cur_cost) {
                        cur = clean;
                        cur_cost = clean_c;
                    }
                    try_record_candidate(cur, cur_cost, "sa_t" + std::to_string(tid));
                }
                if (cur_cost <= local_best_cost) {
                    local_best_cost = cur_cost;
                    local_best = cur;
                }
            }
        }

        total_evals.fetch_add(loc_evals, std::memory_order_relaxed);
        total_valid.fetch_add(loc_valid, std::memory_order_relaxed);
        total_accepted.fetch_add(loc_acc, std::memory_order_relaxed);
        total_neutral.fetch_add(loc_neut, std::memory_order_relaxed);
    }

    double total_sec = std::chrono::duration<double>(
        std::chrono::steady_clock::now() - t_start).count();
    uint64_t ev = total_evals.load();
    uint64_t va = total_valid.load();
    uint64_t ac = total_accepted.load();
    uint64_t ne = total_neutral.load();

    std::cout << "\n============================================================\n";
    std::cout << "[phys_sa] Finished in " << std::fixed << std::setprecision(2) << total_sec << "s\n";
    std::cout << "  Total evaluations : " << ev << " (" << (ev / std::max(0.01, total_sec) / 1e6) << " M/s)\n";
    std::cout << "  Valid schedules   : " << va << " (" << (100.0 * va / std::max<uint64_t>(1, ev)) << "%)\n";
    std::cout << "  Accepted moves    : " << ac << " (neutral=" << ne << ")\n";
    std::cout << "  Global best cost  : " << global_best_cost << "\n";
    std::cout << "  Pool candidates   : " << pool.size() << "\n";
    std::cout << "============================================================\n";

    // Sort pool by cost ascending and dump up to 50 diverse candidates to work/pool_cand_*.ir
    std::sort(pool.begin(), pool.end(), [](const PoolEntry& a, const PoolEntry& b) {
        if (a.cost != b.cost) return a.cost < b.cost;
        return a.sig < b.sig;
    });

    // Clean old pool files if any
    for (const auto& entry : fs::directory_iterator(work_dir)) {
        std::string fn = entry.path().filename().string();
        if (fn.rfind("pool_cand_", 0) == 0 && entry.path().extension() == ".ir") {
            fs::remove(entry.path());
        }
    }

    int dumped = 0;
    for (size_t i = 0; i < pool.size() && dumped < 50; ++i) {
        std::string ir = emit_ir(pool[i].prog);
        int ver = score_4x4_exact(ir);
        if (ver != pool[i].cost) {
            std::cerr << "Skipping pool entry " << i << " due to verifier mismatch!\n";
            continue;
        }
        char buf[64];
        std::snprintf(buf, sizeof(buf), "pool_cand_%02d_%d.ir", dumped, ver);
        fs::path out_p = work_dir / buf;
        std::ofstream ofs(out_p);
        ofs << ir;
        ofs.close();
        dumped++;
    }
    std::cout << "[phys_sa] Dumped " << dumped << " verified diverse candidates to " << work_dir << "/pool_cand_*.ir\n";

    if (global_best_cost < 667) {
        std::string win_ir = emit_ir(global_best_prog);
        int ver = score_4x4_exact(win_ir);
        if (ver == global_best_cost) {
            std::ofstream ofs(cand_ir_path);
            ofs << win_ir;
            ofs.close();
            std::cout << "[phys_sa] CERTIFIED NEW RECORD (" << ver << " < 667) written to " << cand_ir_path << "!\n";
        }
    } else {
        std::cout << "[phys_sa] Best score = " << global_best_cost << " (control 667 preserved in candidate/best_4x4.ir).\n";
    }
    return 0;
}
