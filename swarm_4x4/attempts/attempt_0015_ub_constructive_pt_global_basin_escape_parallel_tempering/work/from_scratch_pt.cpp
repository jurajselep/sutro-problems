// Wave 4 Lane ub_constructive_pt (Attempt 0015):
// From-Scratch Multi-Topology Generator + C++20 OpenMP Replica-Exchange Parallel Tempering
//
// ZERO seeding from best_667.ir or best_675.ir! Synthesizes 100% de-novo classical 64-mul
// contraction schedules across 4 distinct topology families:
//   (A) fam_morton_2x2     : 2x2 blocked Morton / snake Z-order (8 B-inputs die at mul #32!)
//   (B) fam_outer_k        : Outer-product k-panels (k=0..3, 16 muls/k, (2+2) vs chain trees)
//   (C) fam_col_hybrid     : Column-major & asymmetric (2 rows A -> 2+2 cols B / peel) hybrids
//   (D) fam_greedy_look    : Multi-step lookahead register-pressure-minimizing contraction builder
//
// Runs 6-replica Parallel Tempering (T in [0.15 .. 3.50], Metropolis exchange every 2,000 steps)
// with copy-carrying macro-block contraction swaps ((i,k) 4-mul panels, (k,j) 4-mul panels,
// (i,j) 4-mul dot products, panel gather, contiguous block swaps/reversals, row/col/k swaps),
// dynamic K-copy split/coalesce, input home & t=0 opening swaps, Kempe swaps, and (2+2) tree flips.
//
// Compile:
//   g++ -O3 -march=native -std=c++20 -fopenmp work/from_scratch_pt.cpp -o work/from_scratch_pt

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
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

namespace fs = std::filesystem;

static constexpr int NUM_REPLICAS = 6;       // Strictly <= 6 OpenMP threads
static constexpr int MAX_ADDR = 60;          // 1..60 fits in uint64_t (1ULL << a)
static constexpr int MAX_OPS = 160;
static constexpr int MAX_VALS = 32 + MAX_OPS;
static constexpr int MAX_TAGS = 288;
static constexpr int MIN_COPIES = 0;         // Allow pure 0-copy up to 30-copy de-novo evolution
static constexpr int MAX_COPIES = 30;
static constexpr int INF_COST = 1000000000;
static constexpr int EXCHANGE_STEPS = 2000;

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

struct MulTriple {
    uint8_t r, k, j;
};

struct TreeStep {
    uint8_t a, b;
};
struct TreeSpec {
    TreeStep steps[3];
};

static constexpr TreeSpec TREES_15[15] = {
    {{{0, 1}, {2, 3}, {4, 5}}}, // 0: (0+1) + (2+3)  [balanced]
    {{{0, 2}, {1, 3}, {4, 5}}}, // 1: (0+2) + (1+3)  [balanced]
    {{{0, 3}, {1, 2}, {4, 5}}}, // 2: (0+3) + (1+2)  [balanced]
    {{{0, 1}, {4, 2}, {5, 3}}}, // 3: (((0+1)+2)+3)  [eager chain]
    {{{0, 1}, {4, 3}, {5, 2}}}, // 4
    {{{0, 2}, {4, 1}, {5, 3}}}, // 5
    {{{0, 2}, {4, 3}, {5, 1}}}, // 6
    {{{0, 3}, {4, 1}, {5, 2}}}, // 7
    {{{0, 3}, {4, 2}, {5, 1}}}, // 8
    {{{1, 2}, {4, 0}, {5, 3}}}, // 9
    {{{1, 2}, {4, 3}, {5, 0}}}, // 10
    {{{1, 3}, {4, 0}, {5, 2}}}, // 11
    {{{1, 3}, {4, 2}, {5, 0}}}, // 12
    {{{2, 3}, {4, 0}, {5, 1}}}, // 13
    {{{2, 3}, {4, 1}, {5, 0}}}, // 14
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
                dst = oprs[0]; s1 = oprs[1]; s2 = oprs[2];
            } else if (oprs.size() == 2) {
                dst = oprs[0]; s1 = oprs[0]; s2 = oprs[1];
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
                    for (int u = 0; u < 32; ++u)
                        R.c1[u] += A.c0 * B.c1[u] + B.c0 * A.c1[u];
                    for (int u = 0; u < 32; ++u)
                        for (int v = u; v < 32; ++v)
                            R.c2[u][v] += A.c0 * B.c2[u][v] + B.c0 * A.c2[u][v];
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
// Exact O(N) Liveness, SSA Linkage & Semantic Trace Analysis
// ============================================================================
struct TraceInfo {
    int nV;
    int birth[MAX_VALS];
    int last_read[MAX_VALS];
    int nreads[MAX_VALS];
    uint8_t phys_addr[MAX_VALS];
    uint16_t sem_tag[MAX_VALS];
    int op_s1_ssa[MAX_OPS];
    int op_s2_ssa[MAX_OPS];
    int out_ssa[16];
    uint64_t live_after_step[MAX_OPS + 1];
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

void prune_dead_copies_concrete(ConcreteProg& p) {
    while (true) {
        TraceInfo ti;
        if (!build_trace_info(p, ti)) return;
        if (ti.n_copies <= MIN_COPIES) return;
        int victim = -1;
        for (int i = 0; i < p.n_ops; ++i) {
            if (p.ops[i].kind == OP_COPY && ti.nreads[32 + i] == 0) {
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
    prune_dead_copies_concrete(cand);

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

    // Addresses 1..60: tier 8 has addresses 50..60 (cap 11)
    static constexpr int TIER_CAP[9] = {0, 1, 3, 5, 7, 9, 11, 13, 11};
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
// Ultra-Fast Sequential Exact-MWIS Dynamic Programming Interval Allocator (~1.5us)
// Peels exact maximum-weight independent sets register-by-register (addr = 1, 2, ...),
// automatically evicting long-lived inputs out of fast scratchpad registers in favor of
// high-density short-lived temporaries & staging copies, then polishes with tier swaps!
// ============================================================================
int dp_interval_repack_concrete(ConcreteProg& p, int cur_cost, bool full_polish = false) {
    ConcreteProg cand = p;
    prune_dead_copies_concrete(cand);

    TraceInfo ti;
    if (!build_trace_info(cand, ti)) return cur_cost;

    const int M = cand.n_ops;
    const int nV = ti.nV;
    const int T_end = M + 1;

    int b_iv[MAX_VALS];
    int e_iv[MAX_VALS];
    int head_at_e[MAX_OPS + 2];
    int next_at_e[MAX_VALS];
    std::fill(head_at_e, head_at_e + T_end + 1, -1);

    for (int v = 0; v < nV; ++v) {
        b_iv[v] = ti.birth[v];
        e_iv[v] = std::max(ti.birth[v] + 1, ti.last_read[v]);
        next_at_e[v] = head_at_e[e_iv[v]];
        head_at_e[e_iv[v]] = v;
    }

    bool assigned[MAX_VALS] = {false};
    uint8_t new_addr[MAX_VALS] = {0};
    int rem = nV;

    int dp[MAX_OPS + 2];
    int pick_v[MAX_OPS + 2];

    for (int addr = 1; addr <= MAX_ADDR && rem > 0; ++addr) {
        dp[0] = 0;
        pick_v[0] = -1;
        for (int g = 1; g <= T_end; ++g) {
            int best_w = dp[g - 1];
            int best_v = -1;
            for (int v = head_at_e[g]; v != -1; v = next_at_e[v]) {
                if (assigned[v]) continue;
                int span = g - b_iv[v];
                int w = (ti.nreads[v] << 10) + std::max(0, 256 - span);
                int cand_w = dp[b_iv[v]] + w;
                if (cand_w > best_w) {
                    best_w = cand_w;
                    best_v = v;
                }
            }
            dp[g] = best_w;
            pick_v[g] = best_v;
        }
        int g = T_end;
        while (g > 0) {
            int v = pick_v[g];
            if (v >= 0) {
                assigned[v] = true;
                new_addr[v] = static_cast<uint8_t>(addr);
                rem--;
                g = b_iv[v];
            } else {
                --g;
            }
        }
    }
    if (rem > 0) return cur_cost;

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

    reroute_to_cheapest_replicas(rep);
    int nc = eval_and_verify_classical(rep);
    if (nc >= INF_COST) return cur_cost;
    if (full_polish) {
        nc = ssa_tier_repack_concrete(rep, nc);
    }
    if (nc <= cur_cost) {
        p = rep;
        return nc;
    }
    return cur_cost;
}

// ============================================================================
// SSA Realizer with Fast First-Fit Interval Collision Repair
// ============================================================================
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

    // Map arbitrary non-negative old_vid (up to 512) to sequential 0..31+M
    int vid_remap[512];
    std::fill(std::begin(vid_remap), std::end(vid_remap), -1);
    for (int u = 0; u < 32; ++u) vid_remap[u] = u;
    for (int i = 0; i < M; ++i) {
        if (nodes[i].old_vid < 32 || nodes[i].old_vid >= 512) return false;
        vid_remap[nodes[i].old_vid] = 32 + i;
    }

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

        if (nodes[i].s1_vid < 0 || nodes[i].s1_vid >= 512) return false;
        int v1 = vid_remap[nodes[i].s1_vid];
        if (v1 < 0 || v1 >= vd) return false;
        s1_new[i] = v1;
        last_r[v1] = std::max(last_r[v1], i + 1);

        if (nodes[i].kind != OP_COPY) {
            if (nodes[i].s2_vid < 0 || nodes[i].s2_vid >= 512) return false;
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
        if (out_old_vid[c] < 32 || out_old_vid[c] >= 512) return false;
        int vo = vid_remap[out_old_vid[c]];
        if (vo < 32 || vo >= nV) return false;
        out_new[c] = vo;
        last_r[vo] = M + 1;
    }

    uint64_t gap_used[MAX_OPS + 2] = {0};
    for (int v = 0; v < nV; ++v) {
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
            int lim_a = std::min(MAX_ADDR, std::max(max_a, 49));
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

// ============================================================================
// Mutation Operators (Fine-Grained + Global Macro-Block Contraction Swaps)
// ============================================================================

// 1. Dynamic Live-Range Split / Mid-Program Compaction / t=0 Fast-Home Opening
bool mut_insert_copy(ConcreteProg& p, const TraceInfo& ti, Rng& rng, int max_a) {
    if (ti.n_copies >= MAX_COPIES || p.n_ops >= MAX_OPS - 1) return false;

    uint32_t mode = rng.bounded(10);
    if (mode < 7) {
        int cands[MAX_VALS * 2];
        int nc = 0;
        for (int v = 0; v < ti.nV; ++v) {
            int op_reads = ti.nreads[v] - ((ti.last_read[v] == p.n_ops + 1) ? 1 : 0);
            if (op_reads >= 2 && ti.phys_addr[v] >= 5) {
                cands[nc++] = v;
                if (ti.phys_addr[v] >= 17) cands[nc++] = v;
            }
        }
        if (nc == 0) return false;

        int v = cands[rng.bounded(nc)];
        uint8_t src_a = ti.phys_addr[v];

        int uses[MAX_OPS];
        int nu = 0;
        int k_start = (v < 32) ? 0 : (v - 32 + 1);
        for (int k = k_start; k < p.n_ops; ++k) {
            if (ti.op_s1_ssa[k] == v || ti.op_s2_ssa[k] == v) uses[nu++] = k;
        }
        if (nu < 2) return false;

        int idx_lo = 0, idx_hi = nu - 1;
        if (nu <= 4 && rng.bounded(3) == 0) {
            idx_lo = 0;
            idx_hi = nu - 1;
        } else if (rng.bounded(10) < 6) {
            int r = rng.range(2, std::min(4, nu));
            idx_lo = nu - r;
            idx_hi = nu - 1;
        } else {
            int r = rng.range(2, std::min(4, nu));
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

        uint8_t a_dst = valid_dsts[0];
        if (nvd > 1 && rng.bounded(3) == 0) {
            a_dst = valid_dsts[rng.bounded(std::min(nvd, 3))];
        }

        for (int ui = idx_lo; ui <= idx_hi; ++ui) {
            int k = uses[ui];
            if (ti.op_s1_ssa[k] == v) p.ops[k].s1 = a_dst;
            if (ti.op_s2_ssa[k] == v) p.ops[k].s2 = a_dst;
        }
        for (int k = p.n_ops; k > ins_idx; --k) p.ops[k] = p.ops[k - 1];
        p.ops[ins_idx] = PhysOp{OP_COPY, a_dst, src_a, 0};
        p.n_ops++;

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
        // Mode B: t=0 Fast-Home Opening Backup
        uint8_t empty_init[32];
        int ne = 0;
        for (int a = 17; a <= max_a; ++a) {
            if (!(ti.init_mask & (1ULL << a))) empty_init[ne++] = static_cast<uint8_t>(a);
        }
        if (ne == 0) return false;
        uint8_t a_bak = empty_init[rng.bounded(ne)];

        int cand_u[32];
        int ncu = 0;
        for (int u = 0; u < 32; ++u) {
            if (ti.nreads[u] >= 2) {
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
            int fast_w[9];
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

// 2. Dynamic Live-Range Coalesce / Conflict Eviction / Reader Peel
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
        apply_recolor_ssa_val(p, ti, v_copy, s);
        for (int i = c_idx; i + 1 < p.n_ops; ++i) p.ops[i] = p.ops[i + 1];
        p.n_ops--;
        return true;
    }

    if (n_clob == 1) {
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

    if (c_idx <= 5 && v_src < 32 && !(ti.init_mask & (1ULL << d))) {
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

// 3. Dead-Slot SSA Definition Recoloring + 2-Arg <-> 3-Arg ADD Retargeting
bool mut_recolor_def(ConcreteProg& p, const TraceInfo& ti, Rng& rng, int max_a) {
    int v;
    if (rng.bounded(10) < 4) {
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
        chosen = valid[rng.bounded(std::min(nv, 3))];
    } else {
        chosen = valid[rng.bounded(nv)];
    }
    apply_recolor_ssa_val(p, ti, v, chosen);
    return true;
}

// 4. Input Home Swap & t=0 Fast-Opening Target Swap
bool mut_input_home_swap(ConcreteProg& p, const TraceInfo& ti, Rng& rng, int max_a) {
    // Mode A (50%): Swap input u1's home with input u2's home via interference-free Kempe component at t=0
    // Mode B (50%): Move an input u into an empty initial slot, or swap two un-clobbered inputs directly
    if (rng.bounded(2) == 0) {
        int u1 = rng.bounded(32);
        int u2 = rng.bounded(32);
        if (u1 == u2) u2 = (u1 + 1) & 31;
        uint8_t a = p.in_addr[u1];
        uint8_t b = p.in_addr[u2];
        if (a == b) return false;

        // Connected component of {u1, u2} in (a, b) interference graph
        const int nV = ti.nV;
        uint8_t col[MAX_VALS];
        int b_iv[MAX_VALS], e_iv[MAX_VALS];
        for (int v = 0; v < nV; ++v) {
            col[v] = ti.phys_addr[v];
            b_iv[v] = ti.birth[v];
            e_iv[v] = std::max(ti.birth[v] + 1, ti.last_read[v]);
        }
        bool vis[MAX_VALS] = {false};
        int queue[MAX_VALS];
        int qh = 0, qt = 0;
        vis[u1] = true;
        queue[qt++] = u1;
        while (qh < qt) {
            int x = queue[qh++];
            for (int w = 0; w < nV; ++w) {
                if (!vis[w] && (col[w] == a || col[w] == b)) {
                    if (std::max(b_iv[x], b_iv[w]) < std::min(e_iv[x], e_iv[w])) {
                        vis[w] = true;
                        queue[qt++] = w;
                    }
                }
            }
        }
        for (int k = 0; k < qt; ++k) {
            int x = queue[k];
            col[x] = (col[x] == a) ? b : a;
        }
        for (int u = 0; u < 32; ++u) p.in_addr[u] = col[u];
        for (int i = 0; i < p.n_ops; ++i) {
            p.ops[i].dst = col[32 + i];
            p.ops[i].s1 = col[ti.op_s1_ssa[i]];
            if (p.ops[i].kind != OP_COPY) p.ops[i].s2 = col[ti.op_s2_ssa[i]];
        }
        for (int c = 0; c < 16; ++c) p.out_addr[c] = col[ti.out_ssa[c]];
        return true;
    } else {
        // Retarget a t=0 backup copy (c_idx <= 4) from old input u_old to another early-used input u_new!
        int bak_c = -1;
        for (int i = 0; i < std::min(5, p.n_ops); ++i) {
            if (p.ops[i].kind == OP_COPY && ti.op_s1_ssa[i] < 32 && p.ops[i].s1 <= 9 && p.ops[i].dst >= 16) {
                bak_c = i;
                break;
            }
        }
        if (bak_c < 0) {
            // Fall back to moving a random input u to an empty slot in 1..max_a
            int u = rng.bounded(32);
            uint8_t valid[64];
            int nv = 0;
            for (int a = 1; a <= max_a; ++a) {
                if (can_recolor_ssa_val(p, ti, u, static_cast<uint8_t>(a))) valid[nv++] = static_cast<uint8_t>(a);
            }
            if (nv == 0) return false;
            apply_recolor_ssa_val(p, ti, u, valid[rng.bounded(nv)]);
            return true;
        }

        int u_old = ti.op_s1_ssa[bak_c];
        int v_bak = 32 + bak_c;
        uint8_t a_fast = p.in_addr[u_old];
        uint8_t a_bak = p.ops[bak_c].dst;

        // Pick an input u_new != u_old at slow_a >= 10 whose first read happens before a_fast's next overwrite
        int next_write_fast = p.n_ops;
        for (int k = bak_c + 1; k < p.n_ops; ++k) {
            if (p.ops[k].dst == a_fast) { next_write_fast = k; break; }
        }
        int cands[32];
        int nc = 0;
        for (int u = 0; u < 32; ++u) {
            if (u == u_old || p.in_addr[u] <= 9 || ti.nreads[u] < 2) continue;
            int first_r = p.n_ops;
            for (int k = bak_c + 1; k < p.n_ops; ++k) {
                if (ti.op_s1_ssa[k] == u || ti.op_s2_ssa[k] == u) { first_r = k; break; }
            }
            if (first_r < next_write_fast) cands[nc++] = u;
        }
        if (nc == 0) return false;
        int u_new = cands[rng.bounded(nc)];
        uint8_t a_slow = p.in_addr[u_new];

        // Check a_slow is not overwritten before max(last_read(u_old), last_read(v_bak))
        int old_end = std::max(ti.last_read[u_old], ti.last_read[v_bak]) - 1;
        for (int k = 0; k < old_end; ++k) {
            if (p.ops[k].dst == a_slow) return false;
        }
        // Check a_bak is not overwritten before u_new's last read
        int new_end = ti.last_read[u_new] - 1;
        for (int k = bak_c + 1; k < new_end; ++k) {
            if (p.ops[k].dst == a_bak) return false;
        }

        // Coalesce u_old into a_slow, place u_new at a_fast with copy a_bak, a_fast at bak_c!
        p.in_addr[u_old] = a_slow;
        p.in_addr[u_new] = a_fast;
        bool used_fast_once = false;
        for (int k = 0; k < p.n_ops; ++k) {
            if (k == bak_c) continue;
            if (ti.op_s1_ssa[k] == u_old || ti.op_s1_ssa[k] == v_bak) p.ops[k].s1 = a_slow;
            if (ti.op_s2_ssa[k] == u_old || ti.op_s2_ssa[k] == v_bak) p.ops[k].s2 = a_slow;

            if (ti.op_s1_ssa[k] == u_new) {
                if (!used_fast_once && k > bak_c && k < next_write_fast) {
                    p.ops[k].s1 = a_fast;
                    used_fast_once = true;
                } else if (k > bak_c) {
                    p.ops[k].s1 = a_bak;
                } else {
                    p.ops[k].s1 = a_fast;
                }
            }
            if (ti.op_s2_ssa[k] == u_new) {
                if (!used_fast_once && k > bak_c && k < next_write_fast) {
                    p.ops[k].s2 = a_fast;
                    used_fast_once = true;
                } else if (k > bak_c) {
                    p.ops[k].s2 = a_bak;
                } else {
                    p.ops[k].s2 = a_fast;
                }
            }
        }
        return used_fast_once;
    }
}

// 5. Connected-Component Kempe-Chain Swap & Global 2/3-Cycles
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

// 6. Dependency-Safe Topological Shift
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
        int delta = rng.range(-7, 7);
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

// 7. 15-Tree Associative ADD Rotation (heavily sampling (2+2) balanced flips + delays)
bool mut_rotate_add_tree(ConcreteProg& p, const TraceInfo& ti, Rng& rng, int max_a) {
    int c = rng.bounded(16);
    int tree_id;
    uint32_t r = rng.bounded(10);
    if (r < 4) tree_id = 0;
    else if (r < 6) tree_id = rng.range(1, 2);
    else if (r < 8) tree_id = 3;
    else tree_id = rng.range(4, 14);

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
    int fresh_vid = 32 + p.n_ops + 8;
    const TreeSpec& spec = TREES_15[tree_id];

    for (int s = 0; s < 3; ++s) {
        int u = spec.steps[s].a;
        int v = spec.steps[s].b;
        if (node_pos[u] > node_pos[v]) std::swap(u, v);
        int ins_pos = node_pos[v] + 1;
        if (rng.bounded(4) == 0 && ins_pos < static_cast<int>(base.size())) {
            ins_pos = std::min(static_cast<int>(base.size()), ins_pos + rng.range(1, 3));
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

// ============================================================================
// Copy-Carrying Global Contraction Sequence Rebuilder
// Given any permutation perm[0..63] of the 64 multiplications in p:
//   - Carries cohesive input staging copies right before their moved mul cluster
//   - Dissolves torn scratchpad copies cleanly back to their parent SSA input/backup
//   - Optionally stages newly formed contiguous multi-use input runs into addr 1
//   - Rebuilds all 16 reduction trees (preserving or flipping (2+2) vs chain)
// ============================================================================
bool is_cell_balanced(const ConcreteProg& p, const TraceInfo& ti, int c) {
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
    return has_a && has_b;
}

bool rebuild_from_mul_perm(
    ConcreteProg& p,
    const TraceInfo& ti,
    const int perm[64],      // perm[new_m] = old_m (0..63)
    bool allow_auto_stage,
    int max_a,
    Rng& rng
) {
    int old_mul_op[64];
    int nm_chk = 0;
    for (int i = 0; i < p.n_ops; ++i) {
        if (p.ops[i].kind == OP_MUL) {
            if (nm_chk >= 64) return false;
            old_mul_op[nm_chk++] = i;
        }
    }
    if (nm_chk != 64) return false;

    int inv_perm[64];
    for (int new_m = 0; new_m < 64; ++new_m) {
        int old_m = perm[new_m];
        if (old_m < 0 || old_m >= 64) return false;
        inv_perm[old_m] = new_m;
    }

    int mul_s1[64], mul_s2[64];
    for (int m = 0; m < 64; ++m) {
        int oi = old_mul_op[m];
        mul_s1[m] = ti.op_s1_ssa[oi];
        mul_s2[m] = ti.op_s2_ssa[oi];
    }

    // Check which input copies have child copy readers
    bool has_copy_child[MAX_VALS] = {false};
    for (int i = 0; i < p.n_ops; ++i) {
        if (p.ops[i].kind == OP_COPY && is_input_tag(ti.sem_tag[32 + i])) {
            int s = ti.op_s1_ssa[i];
            if (s >= 32) has_copy_child[s] = true;
        }
    }

    // Unwind torn scratchpad copies (dst <= 9) in reverse topological order
    for (int i = p.n_ops - 1; i >= 0; --i) {
        if (p.ops[i].kind != OP_COPY || !is_input_tag(ti.sem_tag[32 + i])) continue;
        int v = 32 + i;
        int src_v = ti.op_s1_ssa[i];
        if (p.ops[i].dst <= 9 && !has_copy_child[v]) {
            int r_m[16];
            int nr = 0;
            for (int m = 0; m < 64; ++m) {
                if ((mul_s1[m] == v || mul_s2[m] == v) && nr < 16) r_m[nr++] = m;
            }
            if (nr == 0) continue;
            std::sort(r_m, r_m + nr, [&](int a, int b) { return inv_perm[a] < inv_perm[b]; });
            int first_nm = inv_perm[r_m[0]];
            int kept = 0;
            for (int q = 0; q < nr; ++q) {
                int m = r_m[q];
                if (inv_perm[m] - first_nm <= 8) {
                    kept++;
                } else {
                    if (mul_s1[m] == v) mul_s1[m] = src_v;
                    if (mul_s2[m] == v) mul_s2[m] = src_v;
                }
            }
            if (kept < 2) {
                for (int q = 0; q < nr; ++q) {
                    int m = r_m[q];
                    if (mul_s1[m] == v) mul_s1[m] = src_v;
                    if (mul_s2[m] == v) mul_s2[m] = src_v;
                }
            }
        }
    }

    // Compute earliest new_m in each input copy's transitive reader cone
    int min_nm[MAX_VALS];
    for (int v = 0; v < ti.nV; ++v) min_nm[v] = 999;
    for (int m = 0; m < 64; ++m) {
        int nm = inv_perm[m];
        if (mul_s1[m] >= 32) min_nm[mul_s1[m]] = std::min(min_nm[mul_s1[m]], nm);
        if (mul_s2[m] >= 32) min_nm[mul_s2[m]] = std::min(min_nm[mul_s2[m]], nm);
    }
    for (int i = p.n_ops - 1; i >= 0; --i) {
        if (p.ops[i].kind == OP_COPY && is_input_tag(ti.sem_tag[32 + i])) {
            int v = 32 + i;
            int s = ti.op_s1_ssa[i];
            if (min_nm[v] <= 63 && s >= 32) {
                min_nm[s] = std::min(min_nm[s], min_nm[v]);
            }
        }
    }

    std::vector<int> copies_before_nm[64];
    int kept_copies = 0;
    for (int i = 0; i < p.n_ops; ++i) {
        if (p.ops[i].kind == OP_COPY && is_input_tag(ti.sem_tag[32 + i])) {
            int v = 32 + i;
            if (min_nm[v] > 63) continue; // dead copy
            int s = ti.op_s1_ssa[i];
            int anchor = min_nm[v];
            if (i < 6 && s < 32 && p.in_addr[s] <= 9 && p.ops[i].dst >= 16) {
                anchor = 0; // preserve t=0 opening evacuation at start of schedule
            }
            copies_before_nm[anchor].push_back(i);
            kept_copies++;
        }
    }

    // Optional auto-staging of a newly contiguous >=3-mul run reading an unstaged input/backup
    int fresh_vid = 32 + p.n_ops + 8;
    int stage_target_v = -1;
    int stage_first_nm = -1, stage_last_nm = -1;
    if (allow_auto_stage && kept_copies < MAX_COPIES) {
        for (int start_nm = 0; start_nm <= 61; ++start_nm) {
            int m0 = perm[start_nm];
            int cand_vs[2] = {mul_s1[m0], mul_s2[m0]};
            for (int side = 0; side < 2; ++side) {
                int sv = cand_vs[side];
                uint8_t pa = ti.phys_addr[sv];
                if (pa <= 4) continue;
                int cnt = 0, last_hit = start_nm;
                for (int w = start_nm; w < std::min(64, start_nm + 5); ++w) {
                    int mw = perm[w];
                    if (mul_s1[mw] == sv || mul_s2[mw] == sv) {
                        cnt++;
                        last_hit = w;
                    }
                }
                if (cnt >= 3) {
                    stage_target_v = sv;
                    stage_first_nm = start_nm;
                    stage_last_nm = last_hit;
                    break;
                }
            }
            if (stage_target_v >= 0 && rng.bounded(2) == 0) break;
        }
    }

    std::vector<SsaNode> base;
    base.reserve(140);
    int stage_copy_vid = -1;
    for (int nm = 0; nm < 64; ++nm) {
        for (int ci : copies_before_nm[nm]) {
            base.push_back(SsaNode{OP_COPY, 32 + ci, ti.op_s1_ssa[ci], -1, p.ops[ci].dst});
        }
        if (nm == stage_first_nm && stage_target_v >= 0) {
            stage_copy_vid = fresh_vid++;
            base.push_back(SsaNode{OP_COPY, stage_copy_vid, stage_target_v, -1, 1});
        }
        int old_m = perm[nm];
        int oi = old_mul_op[old_m];
        int s1 = mul_s1[old_m];
        int s2 = mul_s2[old_m];
        if (stage_copy_vid >= 0 && nm >= stage_first_nm && nm <= stage_last_nm) {
            if (s1 == stage_target_v) s1 = stage_copy_vid;
            if (s2 == stage_target_v) s2 = stage_copy_vid;
        }
        base.push_back(SsaNode{OP_MUL, 32 + oi, s1, s2, p.ops[oi].dst});
    }

    // Emit 3 OP_ADDs per output cell c = 0..15
    bool cell_bal[16];
    for (int c = 0; c < 16; ++c) {
        cell_bal[c] = is_cell_balanced(p, ti, c);
        if (rng.bounded(8) == 0) cell_bal[c] = !cell_bal[c];
    }

    int out_vids[16];
    for (int c = 0; c < 16; ++c) {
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
        int tid = cell_bal[c] ? 0 : 3;
        const TreeSpec& spec = TREES_15[tid];
        for (int s = 0; s < 3; ++s) {
            int u = spec.steps[s].a, v = spec.steps[s].b;
            if (mpos[u] > mpos[v]) std::swap(u, v);
            int ins = mpos[v] + 1;
            int my_vid = fresh_vid++;
            uint8_t pref = (s == 2) ? p.out_addr[c] : static_cast<uint8_t>(1 + (s & 1));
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
    reroute_to_cheapest_replicas(cand);
    p = cand;
    return true;
}

// 8. Fine-Grained Copy-Carrying Single/Pair Contraction Swap
bool mut_contraction_swap(ConcreteProg& p, const TraceInfo& ti, Rng& rng, int max_a) {
    int perm[64];
    std::iota(perm, perm + 64, 0);
    int a = rng.bounded(64);
    int b = (rng.bounded(4) < 3) ? std::clamp(a + rng.range(-12, 12), 0, 63) : static_cast<int>(rng.bounded(64));
    if (a == b) b = (a + 1) & 63;
    std::swap(perm[a], perm[b]);
    return rebuild_from_mul_perm(p, ti, perm, /*allow_auto_stage=*/false, max_a, rng);
}

// 9. Macro-Block Global Contraction Swap (Basin Escape Operator!)
//   Mode 0: Swap two (i, k) 4-mul A-panels
//   Mode 1: Swap two (k, j) 4-mul B-panels
//   Mode 2: Swap two (i, j) 4-mul C-dot-products
//   Mode 3: Gather a fragmented (i,k) or (k,j) 2..4 mul group into a contiguous micro-panel
//   Mode 4: Contiguous block swap (length 4, 8, or 16) or 2-opt segment reversal
//   Mode 5: Global row (r1<->r2), col (j1<->j2), or k-slice (k1<->k2) contraction swap
bool mut_macro_block_contraction_swap(ConcreteProg& p, const TraceInfo& ti, Rng& rng, int max_a) {
    MulTriple mtriples[64];
    int nm = 0;
    for (int i = 0; i < p.n_ops; ++i) {
        if (p.ops[i].kind == OP_MUL) {
            if (nm >= 64) return false;
            uint16_t st = ti.sem_tag[32 + i];
            int c = subsum_cell(st);
            int k = __builtin_ctz(static_cast<unsigned>(subsum_mask(st)));
            mtriples[nm++] = MulTriple{
                static_cast<uint8_t>(c >> 2),
                static_cast<uint8_t>(k),
                static_cast<uint8_t>(c & 3)
            };
        }
    }
    if (nm != 64) return false;

    int perm[64];
    std::iota(perm, perm + 64, 0);
    uint32_t mode = rng.bounded(12);

    if (mode < 3) {
        // Mode 0: Swap two (i, k) 4-mul A-panels!
        int ik1 = rng.bounded(16);
        int ik2;
        if (rng.bounded(2) == 0) {
            ik2 = (ik1 & ~3) | ((ik1 + rng.range(1, 3)) & 3); // same row, different k
        } else {
            ik2 = rng.bounded(16);
            if (ik2 == ik1) ik2 = (ik1 + 4) & 15;
        }
        int pos1[4], pos2[4], n1 = 0, n2 = 0;
        for (int m = 0; m < 64; ++m) {
            int ik = (mtriples[m].r << 2) | mtriples[m].k;
            if (ik == ik1 && n1 < 4) pos1[n1++] = m;
            else if (ik == ik2 && n2 < 4) pos2[n2++] = m;
        }
        if (n1 != 4 || n2 != 4) return false;
        // Match by column j so column structure stays coherent!
        std::sort(pos1, pos1 + 4, [&](int a, int b) { return mtriples[a].j < mtriples[b].j; });
        std::sort(pos2, pos2 + 4, [&](int a, int b) { return mtriples[a].j < mtriples[b].j; });
        for (int q = 0; q < 4; ++q) std::swap(perm[pos1[q]], perm[pos2[q]]);
    } else if (mode < 6) {
        // Mode 1: Swap two (k, j) 4-mul B-panels!
        int kj1 = rng.bounded(16);
        int kj2;
        if (rng.bounded(2) == 0) {
            kj2 = ((kj1 + 4 * rng.range(1, 3)) & 15); // same col, different k
        } else {
            kj2 = rng.bounded(16);
            if (kj2 == kj1) kj2 = (kj1 + 1) & 15;
        }
        int pos1[4], pos2[4], n1 = 0, n2 = 0;
        for (int m = 0; m < 64; ++m) {
            int kj = (mtriples[m].k << 2) | mtriples[m].j;
            if (kj == kj1 && n1 < 4) pos1[n1++] = m;
            else if (kj == kj2 && n2 < 4) pos2[n2++] = m;
        }
        if (n1 != 4 || n2 != 4) return false;
        std::sort(pos1, pos1 + 4, [&](int a, int b) { return mtriples[a].r < mtriples[b].r; });
        std::sort(pos2, pos2 + 4, [&](int a, int b) { return mtriples[a].r < mtriples[b].r; });
        for (int q = 0; q < 4; ++q) std::swap(perm[pos1[q]], perm[pos2[q]]);
    } else if (mode < 8) {
        // Mode 2: Swap two (i, j) 4-mul C-dot-products!
        int c1 = rng.bounded(16);
        int c2 = rng.bounded(16);
        if (c1 == c2) c2 = (c1 + 1) & 15;
        int pos1[4], pos2[4], n1 = 0, n2 = 0;
        for (int m = 0; m < 64; ++m) {
            int c = (mtriples[m].r << 2) | mtriples[m].j;
            if (c == c1 && n1 < 4) pos1[n1++] = m;
            else if (c == c2 && n2 < 4) pos2[n2++] = m;
        }
        if (n1 != 4 || n2 != 4) return false;
        std::sort(pos1, pos1 + 4, [&](int a, int b) { return mtriples[a].k < mtriples[b].k; });
        std::sort(pos2, pos2 + 4, [&](int a, int b) { return mtriples[a].k < mtriples[b].k; });
        for (int q = 0; q < 4; ++q) std::swap(perm[pos1[q]], perm[pos2[q]]);
    } else if (mode < 10) {
        // Mode 3: Micro-Panel Gather! Gather 2 or 4 muls of a shared A[r,k] or B[k,j] together!
        bool share_A = (rng.bounded(2) == 0);
        int key = rng.bounded(16);
        int grp[4], ng = 0;
        for (int m = 0; m < 64; ++m) {
            int mk = share_A ? ((mtriples[m].r << 2) | mtriples[m].k)
                             : ((mtriples[m].k << 2) | mtriples[m].j);
            if (mk == key && ng < 4) grp[ng++] = m;
        }
        if (ng != 4) return false;
        int take = (rng.bounded(2) == 0) ? 4 : 2;
        int start_g = (take == 4) ? 0 : rng.range(0, 2);
        // If already contiguous, return false
        bool already_contig = true;
        for (int q = 1; q < take; ++q) {
            if (grp[start_g + q] != grp[start_g] + q) already_contig = false;
        }
        if (already_contig) return false;
        int anchor = grp[start_g + rng.bounded(take)];
        bool is_sel[64] = {false};
        for (int q = 0; q < take; ++q) is_sel[grp[start_g + q]] = true;

        std::vector<int> seq;
        seq.reserve(64);
        bool inserted = false;
        for (int m = 0; m < 64; ++m) {
            if (m == anchor) {
                for (int q = 0; q < take; ++q) seq.push_back(grp[start_g + q]);
                inserted = true;
            }
            if (!is_sel[m]) seq.push_back(m);
        }
        if (!inserted || static_cast<int>(seq.size()) != 64) return false;
        for (int m = 0; m < 64; ++m) perm[m] = seq[m];
    } else if (mode == 10) {
        // Mode 4: Contiguous Macro-Block Swap or 2-Opt Reversal (len 4, 8, or 16)
        static constexpr int LENS[3] = {4, 8, 16};
        int L = LENS[rng.bounded(3)];
        if (rng.bounded(3) == 0) {
            int s = rng.range(0, 64 - L);
            std::reverse(perm + s, perm + s + L);
        } else {
            int nblocks = 64 / L;
            int b1 = rng.bounded(nblocks);
            int b2 = rng.bounded(nblocks);
            if (b1 == b2) b2 = (b1 + 1) % nblocks;
            for (int q = 0; q < L; ++q) std::swap(perm[b1 * L + q], perm[b2 * L + q]);
        }
    } else {
        // Mode 5: Global Row (r1<->r2), Col (j1<->j2), or k-Slice (k1<->k2) Swap!
        int axis = rng.bounded(3);
        int x1 = rng.bounded(4), x2 = rng.bounded(4);
        if (x1 == x2) x2 = (x1 + 1) & 3;
        int pos1[16], pos2[16], n1 = 0, n2 = 0;
        auto sub_key = [&](int m) -> int {
            if (axis == 0) return (mtriples[m].k << 2) | mtriples[m].j;
            if (axis == 1) return (mtriples[m].r << 2) | mtriples[m].k;
            return (mtriples[m].r << 2) | mtriples[m].j;
        };
        for (int m = 0; m < 64; ++m) {
            int v = (axis == 0) ? mtriples[m].r : ((axis == 1) ? mtriples[m].j : mtriples[m].k);
            if (v == x1 && n1 < 16) pos1[n1++] = m;
            else if (v == x2 && n2 < 16) pos2[n2++] = m;
        }
        if (n1 != 16 || n2 != 16) return false;
        std::sort(pos1, pos1 + 16, [&](int a, int b) { return sub_key(a) < sub_key(b); });
        std::sort(pos2, pos2 + 16, [&](int a, int b) { return sub_key(a) < sub_key(b); });
        for (int q = 0; q < 16; ++q) std::swap(perm[pos1[q]], perm[pos2[q]]);
    }

    return rebuild_from_mul_perm(p, ti, perm, /*allow_auto_stage=*/(rng.bounded(2) == 0), max_a, rng);
}

// ============================================================================
// Signatures & Diagnostics
// ============================================================================
// Coarse Contraction-Basin Signature: hashes ONLY the 64-mul contraction topology
// (4-mul windows + dead-input set at mul #32 + (2+2) tree mask), ignoring register colors!
uint64_t contraction_basin_signature(const ConcreteProg& p, const TraceInfo& ti) {
    uint16_t mtags[64];
    int nm = 0;
    uint32_t rem_mask_after32 = 0;
    for (int i = 0; i < p.n_ops; ++i) {
        if (p.ops[i].kind == OP_MUL && nm < 64) {
            uint16_t st = ti.sem_tag[32 + i];
            mtags[nm] = st;
            if (nm >= 32) {
                int c = subsum_cell(st);
                int k = __builtin_ctz(static_cast<unsigned>(subsum_mask(st)));
                int ua = ((c >> 2) << 2) | k;
                int ub = 16 + (k << 2) + (c & 3);
                rem_mask_after32 |= (1U << ua) | (1U << ub);
            }
            nm++;
        }
    }
    uint64_t h = 0x517cc1b727220a95ULL ^ static_cast<uint64_t>(rem_mask_after32);
    // Hash 16 unordered 4-mul macro-windows so minor within-panel reorderings map to the SAME basin,
    // while genuinely different contraction orders map to DIFFERENT basins!
    for (int w = 0; w < 16; ++w) {
        uint16_t blk[4] = {mtags[4 * w], mtags[4 * w + 1], mtags[4 * w + 2], mtags[4 * w + 3]};
        std::sort(blk, blk + 4);
        uint64_t v = (static_cast<uint64_t>(blk[0]) << 45) |
                     (static_cast<uint64_t>(blk[1]) << 30) |
                     (static_cast<uint64_t>(blk[2]) << 15) |
                     static_cast<uint64_t>(blk[3]);
        h ^= v + 0x9e3779b97f4a7c15ULL + (h << 6) + (h >> 2);
    }
    return h;
}

int count_dead_inputs_at_mul32(const ConcreteProg& p, const TraceInfo& ti, int& dead_A, int& dead_B) {
    uint32_t alive_after32 = 0;
    int nm = 0;
    for (int i = 0; i < p.n_ops; ++i) {
        if (p.ops[i].kind == OP_MUL) {
            if (nm >= 32) {
                uint16_t st = ti.sem_tag[32 + i];
                int c = subsum_cell(st);
                int k = __builtin_ctz(static_cast<unsigned>(subsum_mask(st)));
                int ua = ((c >> 2) << 2) | k;
                int ub = 16 + (k << 2) + (c & 3);
                alive_after32 |= (1U << ua) | (1U << ub);
            }
            nm++;
        }
    }
    uint32_t dead = ~alive_after32;
    dead_A = __builtin_popcount(dead & 0xFFFFU);
    dead_B = __builtin_popcount((dead >> 16) & 0xFFFFU);
    return dead_A + dead_B;
}

int count_balanced_trees_concrete(const ConcreteProg& p, const TraceInfo& ti) {
    int bal = 0;
    for (int c = 0; c < 16; ++c)
        if (is_cell_balanced(p, ti, c)) bal++;
    return bal;
}

// ============================================================================
// De-Novo Classical 64-Mul Contraction Generators (ZERO external IR seeding!)
// ============================================================================

// (A) 2x2 Blocked Morton / Z-Order (8 B-inputs die completely after mul #32!)
void gen_family_morton_2x2(int rep_id, std::array<MulTriple, 64>& out_muls, std::array<int, 16>& tree_ids) {
    int idx = 0;
    bool col_outer = (rep_id < 4); // reps 0..3 kill 8 B-inputs at mul #32; reps 4..5 kill 8 A-inputs at mul #32
    bool snake = (rep_id != 2);
    for (int b0 = 0; b0 < 2; ++b0) {
        for (int s1 = 0; s1 < 2; ++s1) {
            int b1 = (snake && (b0 == 1)) ? (1 - s1) : s1;
            int ib = col_outer ? b1 : b0;
            int jb = col_outer ? b0 : b1;
            for (int s2 = 0; s2 < 2; ++s2) {
                int kb = (snake && ((b0 + s1) & 1)) ? (1 - s2) : s2;
                // 2x2x2 sub-cube (ib, jb, kb): 8 multiplications
                if (rep_id % 3 == 0) {
                    // Inner rank-1 outer micro-steps: k0 -> i0 -> j0
                    for (int k0 = 0; k0 < 2; ++k0)
                        for (int i0 = 0; i0 < 2; ++i0)
                            for (int j0 = 0; j0 < 2; ++j0)
                                out_muls[idx++] = MulTriple{
                                    static_cast<uint8_t>(2 * ib + i0),
                                    static_cast<uint8_t>(2 * kb + k0),
                                    static_cast<uint8_t>(2 * jb + j0)};
                } else if (rep_id % 3 == 1) {
                    // Inner A-sharing micro-panels: i0 -> k0 -> j0
                    for (int i0 = 0; i0 < 2; ++i0)
                        for (int k0 = 0; k0 < 2; ++k0)
                            for (int j0 = 0; j0 < 2; ++j0)
                                out_muls[idx++] = MulTriple{
                                    static_cast<uint8_t>(2 * ib + i0),
                                    static_cast<uint8_t>(2 * kb + k0),
                                    static_cast<uint8_t>(2 * jb + j0)};
                } else {
                    // Inner B-sharing micro-panels: j0 -> k0 -> i0
                    for (int j0 = 0; j0 < 2; ++j0)
                        for (int k0 = 0; k0 < 2; ++k0)
                            for (int i0 = 0; i0 < 2; ++i0)
                                out_muls[idx++] = MulTriple{
                                    static_cast<uint8_t>(2 * ib + i0),
                                    static_cast<uint8_t>(2 * kb + k0),
                                    static_cast<uint8_t>(2 * jb + j0)};
                }
            }
        }
    }
    int tid = (rep_id % 2 == 0) ? 0 : 3; // alternate (2+2) balanced vs eager chain
    tree_ids.fill(tid);
}

// (B) Outer-Product k-Panels (k = 0..3, 16 products per k, (2+2) balanced vs linear chains)
void gen_family_outer_k(int rep_id, std::array<MulTriple, 64>& out_muls, std::array<int, 16>& tree_ids) {
    int idx = 0;
    for (int k = 0; k < 4; ++k) {
        if (rep_id < 2) {
            // Snake row-major within each k-panel (A[i,k] used 4x consecutively and dies!)
            for (int s = 0; s < 4; ++s) {
                int r = (k & 1) ? (3 - s) : s;
                for (int j = 0; j < 4; ++j)
                    out_muls[idx++] = MulTriple{static_cast<uint8_t>(r), static_cast<uint8_t>(k), static_cast<uint8_t>(j)};
            }
        } else if (rep_id < 4) {
            // Snake col-major within each k-panel (B[k,j] used 4x consecutively and dies!)
            for (int s = 0; s < 4; ++s) {
                int j = (k & 1) ? (3 - s) : s;
                for (int r = 0; r < 4; ++r)
                    out_muls[idx++] = MulTriple{static_cast<uint8_t>(r), static_cast<uint8_t>(k), static_cast<uint8_t>(j)};
            }
        } else {
            // 2x2 Z-order within each k-panel
            for (int ib = 0; ib < 2; ++ib)
                for (int jb = 0; jb < 2; ++jb) {
                    int jb_s = (ib & 1) ? (1 - jb) : jb;
                    for (int i0 = 0; i0 < 2; ++i0)
                        for (int j0 = 0; j0 < 2; ++j0)
                            out_muls[idx++] = MulTriple{
                                static_cast<uint8_t>(2 * ib + i0),
                                static_cast<uint8_t>(k),
                                static_cast<uint8_t>(2 * jb_s + j0)};
                }
        }
    }
    if (rep_id == 5) {
        for (int c = 0; c < 16; ++c) tree_ids[c] = (c < 8) ? 0 : 3;
    } else {
        tree_ids.fill((rep_id % 2 == 0) ? 0 : 3);
    }
}

// (C) Column-Major & Hybrid (2 Rows of A, then 2 Cols of B / Border Peel) Asymmetric Contractions
void gen_family_col_hybrid(int rep_id, std::array<MulTriple, 64>& out_muls, std::array<int, 16>& tree_ids) {
    int idx = 0;
    if (rep_id == 0) {
        // Pure Column-Major: j = 0..3, k = 0..3, r = 0..3 (kills 4 B-inputs per col!)
        for (int j = 0; j < 4; ++j)
            for (int s = 0; s < 4; ++s) {
                int k = (j & 1) ? (3 - s) : s;
                for (int r = 0; r < 4; ++r)
                    out_muls[idx++] = MulTriple{static_cast<uint8_t>(r), static_cast<uint8_t>(k), static_cast<uint8_t>(j)};
            }
        tree_ids.fill(3);
    } else if (rep_id == 1) {
        // 2-Col Panel Column-Major: (j=0,1) then (j=2,3), sharing A[r,k] across 2 cols, killing 8 B-inputs at mul #32
        for (int jb = 0; jb < 2; ++jb)
            for (int r = 0; r < 4; ++r)
                for (int k = 0; k < 4; ++k)
                    for (int j0 = 0; j0 < 2; ++j0)
                        out_muls[idx++] = MulTriple{
                            static_cast<uint8_t>(r),
                            static_cast<uint8_t>(k),
                            static_cast<uint8_t>(2 * jb + j0)};
        tree_ids.fill(0);
    } else if (rep_id == 2 || rep_id == 3) {
        // Hybrid (2 Rows of A -> 2+2 Cols of B on remaining 2 rows):
        // Phase 1 (32 muls): Rows r=0,1 using 2-row B-sharing panels -> kills 8 A-inputs & finishes 8 C-outputs!
        for (int j = 0; j < 4; ++j)
            for (int k = 0; k < 4; ++k)
                for (int r = 0; r < 2; ++r)
                    out_muls[idx++] = MulTriple{static_cast<uint8_t>(r), static_cast<uint8_t>(k), static_cast<uint8_t>(j)};
        // Phase 2 (32 muls): Cols (j=0,1) then (j=2,3) on r=2,3 -> kills 4 B-inputs per col immediately!
        for (int jb = 0; jb < 2; ++jb)
            for (int j0 = 0; j0 < 2; ++j0) {
                int j = 2 * jb + j0;
                for (int k = 0; k < 4; ++k)
                    for (int r = 2; r < 4; ++r)
                        out_muls[idx++] = MulTriple{static_cast<uint8_t>(r), static_cast<uint8_t>(k), static_cast<uint8_t>(j)};
            }
        tree_ids.fill((rep_id == 2) ? 3 : 0);
    } else if (rep_id == 4) {
        // Dual Hybrid (2 Cols of B j=0,1 -> 2 Rows of A r=0,1 then r=2,3 on j=2,3)
        for (int r = 0; r < 4; ++r)
            for (int k = 0; k < 4; ++k)
                for (int j = 0; j < 2; ++j)
                    out_muls[idx++] = MulTriple{static_cast<uint8_t>(r), static_cast<uint8_t>(k), static_cast<uint8_t>(j)};
        for (int rb = 0; rb < 2; ++rb)
            for (int r0 = 0; r0 < 2; ++r0) {
                int r = 2 * rb + r0;
                for (int k = 0; k < 4; ++k)
                    for (int j = 2; j < 4; ++j)
                        out_muls[idx++] = MulTriple{static_cast<uint8_t>(r), static_cast<uint8_t>(k), static_cast<uint8_t>(j)};
            }
        tree_ids.fill(0);
    } else {
        // Asymmetric L-Border Peel: Row 0 (16) -> Col 0 rem (12) -> Row 1 rem (12) -> Col 1 rem (8) -> 2x2 core (16)
        bool done_cell[4][4] = {};
        auto emit_cell = [&](int r, int j) {
            if (done_cell[r][j]) return;
            done_cell[r][j] = true;
            for (int k = 0; k < 4; ++k)
                out_muls[idx++] = MulTriple{static_cast<uint8_t>(r), static_cast<uint8_t>(k), static_cast<uint8_t>(j)};
        };
        for (int j = 0; j < 4; ++j) emit_cell(0, j);
        for (int r = 1; r < 4; ++r) emit_cell(r, 0);
        for (int j = 1; j < 4; ++j) emit_cell(1, j);
        for (int r = 2; r < 4; ++r) emit_cell(r, 1);
        for (int k = 0; k < 4; ++k)
            for (int r = 2; r < 4; ++r)
                for (int j = 2; j < 4; ++j)
                    out_muls[idx++] = MulTriple{static_cast<uint8_t>(r), static_cast<uint8_t>(k), static_cast<uint8_t>(j)};
        tree_ids.fill(3);
    }
}

// (D) Multi-Step Lookahead Register-Pressure-Minimizing Contraction Builder
void gen_family_greedy_lookahead(int rep_id, Rng& rng, std::array<MulTriple, 64>& out_muls, std::array<int, 16>& tree_ids) {
    bool done[4][4][4] = {};
    int rem_A[16], rem_B[16], cnt_C[16];
    std::fill(std::begin(rem_A), std::end(rem_A), 4);
    std::fill(std::begin(rem_B), std::end(rem_B), 4);
    std::fill(std::begin(cnt_C), std::end(cnt_C), 0);

    struct MicroBurst {
        int n;
        MulTriple m[4];
    };

    // Variant-specific lookahead weights across the 6 replicas
    const double w_live = 10.0 + 2.0 * (rep_id % 3);
    const double w_die  = 4.5 + 1.5 * (rep_id / 2);
    const double w_fin  = 3.0 + 1.0 * (rep_id % 2);
    const double w_run  = 1.8 + 0.6 * ((rep_id + 1) % 3);

    int emitted = 0;
    while (emitted < 64) {
        std::vector<MicroBurst> cands;
        cands.reserve(96);

        // Candidate 1x(2..4) A-sharing bursts
        for (int r = 0; r < 4; ++r) {
            for (int k = 0; k < 4; ++k) {
                MicroBurst b{0, {}};
                for (int j = 0; j < 4; ++j)
                    if (!done[r][k][j]) b.m[b.n++] = MulTriple{static_cast<uint8_t>(r), static_cast<uint8_t>(k), static_cast<uint8_t>(j)};
                if (b.n > 0) cands.push_back(b);
                if (b.n >= 3) {
                    cands.push_back(MicroBurst{2, {b.m[0], b.m[1]}});
                    cands.push_back(MicroBurst{2, {b.m[b.n - 2], b.m[b.n - 1]}});
                }
            }
        }
        // Candidate (2..4)x1 B-sharing bursts
        for (int k = 0; k < 4; ++k) {
            for (int j = 0; j < 4; ++j) {
                MicroBurst b{0, {}};
                for (int r = 0; r < 4; ++r)
                    if (!done[r][k][j]) b.m[b.n++] = MulTriple{static_cast<uint8_t>(r), static_cast<uint8_t>(k), static_cast<uint8_t>(j)};
                if (b.n > 0) cands.push_back(b);
                if (b.n >= 3) {
                    cands.push_back(MicroBurst{2, {b.m[0], b.m[1]}});
                    cands.push_back(MicroBurst{2, {b.m[b.n - 2], b.m[b.n - 1]}});
                }
            }
        }
        // Candidate C-dot-product completion bursts
        for (int r = 0; r < 4; ++r) {
            for (int j = 0; j < 4; ++j) {
                MicroBurst b{0, {}};
                for (int k = 0; k < 4; ++k)
                    if (!done[r][k][j]) b.m[b.n++] = MulTriple{static_cast<uint8_t>(r), static_cast<uint8_t>(k), static_cast<uint8_t>(j)};
                if (b.n >= 1 && b.n <= 2) cands.push_back(b);
            }
        }

        auto eval_burst = [&](const MicroBurst& b, const int rA[16], const int rB[16], const int cC[16],
                              int out_rA[16], int out_rB[16], int out_cC[16]) -> double {
            std::memcpy(out_rA, rA, 16 * sizeof(int));
            std::memcpy(out_rB, rB, 16 * sizeof(int));
            std::memcpy(out_cC, cC, 16 * sizeof(int));
            int deaths = 0, finishes = 0;
            for (int q = 0; q < b.n; ++q) {
                int ia = (b.m[q].r << 2) | b.m[q].k;
                int ib = (b.m[q].k << 2) | b.m[q].j;
                int ic = (b.m[q].r << 2) | b.m[q].j;
                if (--out_rA[ia] == 0) deaths++;
                if (--out_rB[ib] == 0) deaths++;
                if (++out_cC[ic] == 4) finishes++;
            }
            int live_after = 0;
            for (int u = 0; u < 16; ++u) {
                if (out_rA[u] > 0) live_after++;
                if (out_rB[u] > 0) live_after++;
                if (out_cC[u] > 0) live_after++;
            }
            // Lower score is better!
            return w_live * live_after - w_die * deaths - w_fin * finishes - w_run * b.n;
        };

        double best_val = 1e18;
        int best_idx = 0;
        int tA[16], tB[16], tC[16], nA[16], nB[16], nC[16];
        for (int ci = 0; ci < static_cast<int>(cands.size()); ++ci) {
            double s1 = eval_burst(cands[ci], rem_A, rem_B, cnt_C, tA, tB, tC);
            // 1-step lookahead over remaining quick input-death opportunities
            double min_s2 = s1;
            for (int cj = 0; cj < static_cast<int>(cands.size()); cj += 2) {
                const auto& b2 = cands[cj];
                bool disjoint = true;
                for (int q1 = 0; q1 < cands[ci].n && disjoint; ++q1)
                    for (int q2 = 0; q2 < b2.n; ++q2)
                        if (cands[ci].m[q1].r == b2.m[q2].r &&
                            cands[ci].m[q1].k == b2.m[q2].k &&
                            cands[ci].m[q1].j == b2.m[q2].j) { disjoint = false; break; }
                if (!disjoint) continue;
                double s2 = eval_burst(b2, tA, tB, tC, nA, nB, nC);
                if (s2 < min_s2) min_s2 = s2;
            }
            double total = 0.55 * s1 + 0.45 * min_s2 + 0.35 * rng.uniform01();
            if (total < best_val) {
                best_val = total;
                best_idx = ci;
            }
        }

        const MicroBurst& pick = cands[best_idx];
        for (int q = 0; q < pick.n; ++q) {
            const auto& mt = pick.m[q];
            if (done[mt.r][mt.k][mt.j]) continue;
            done[mt.r][mt.k][mt.j] = true;
            rem_A[(mt.r << 2) | mt.k]--;
            rem_B[(mt.k << 2) | mt.j]--;
            cnt_C[(mt.r << 2) | mt.j]++;
            out_muls[emitted++] = mt;
        }
    }
    tree_ids.fill((rep_id % 2 == 0) ? 0 : 3);
}

// ============================================================================
// Pure From-Scratch Constructive Compiler (muls[64] + tree_ids[16] -> ConcreteProg)
// ============================================================================
ConcreteProg compile_from_scratch(
    const std::array<MulTriple, 64>& muls,
    const std::array<int, 16>& tree_ids,
    Rng& rng,
    int& out_zero_copy_cost
) {
    std::vector<SsaNode> base;
    base.reserve(128);
    for (int m = 0; m < 64; ++m) {
        int ua = (muls[m].r << 2) | muls[m].k;
        int ub = 16 + (muls[m].k << 2) + muls[m].j;
        base.push_back(SsaNode{OP_MUL, 32 + m, ua, ub, 1});
    }

    int fresh_vid = 32 + 64;
    int out_vids[16];
    for (int c = 0; c < 16; ++c) {
        int mpos[6] = {-1, -1, -1, -1, -1, -1};
        int mvid[6] = {-1, -1, -1, -1, -1, -1};
        int cnt = 0;
        for (int idx = 0; idx < static_cast<int>(base.size()); ++idx) {
            if (base[idx].kind == OP_MUL) {
                int m = base[idx].old_vid - 32;
                if (((muls[m].r << 2) | muls[m].j) == c && cnt < 4) {
                    mpos[cnt] = idx;
                    mvid[cnt] = base[idx].old_vid;
                    cnt++;
                }
            }
        }
        if (cnt != 4) throw std::runtime_error("compile_from_scratch: cell missing 4 products");
        const TreeSpec& spec = TREES_15[tree_ids[c]];
        for (int s = 0; s < 3; ++s) {
            int u = spec.steps[s].a, v = spec.steps[s].b;
            if (mpos[u] > mpos[v]) std::swap(u, v);
            int ins = mpos[v] + 1;
            int my_vid = fresh_vid++;
            base.insert(base.begin() + ins, SsaNode{OP_ADD, my_vid, mvid[u], mvid[v], 1});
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

    uint8_t in_pref[32];
    for (int u = 0; u < 32; ++u) in_pref[u] = static_cast<uint8_t>(u + 1);

    ConcreteProg prog{};
    if (!realize_ssa_with_repair(in_pref, base, out_vids, 48, rng, prog)) {
        throw std::runtime_error("compile_from_scratch: initial SSA realization failed");
    }
    int c0 = eval_and_verify_classical(prog);
    c0 = dp_interval_repack_concrete(prog, c0);
    out_zero_copy_cost = c0;

    // Algorithmic constructive scratchpad staging pass (purely greedy/neutral, zero external knowledge!)
    int cur_cost = c0;
    TraceInfo ti;
    build_trace_info(prog, ti);
    for (int step = 0; step < 3000; ++step) {
        ConcreteProg cand = prog;
        uint32_t mv = rng.bounded(100);
        bool ok = false;
        if (mv < 45) ok = mut_insert_copy(cand, ti, rng, 38);
        else if (mv < 60) ok = mut_delete_copy(cand, ti, rng, 38);
        else if (mv < 75) ok = mut_recolor_def(cand, ti, rng, 38);
        else if (mv < 88) ok = mut_kempe_ssa(cand, ti, rng, 38);
        else ok = mut_topo_shift(cand, ti, rng, 38);
        if (!ok) continue;
        reroute_to_cheapest_replicas(cand);
        int nc = eval_and_verify_classical(cand);
        if (nc >= INF_COST) continue;
        if (mv < 60 || nc <= cur_cost + 8) nc = dp_interval_repack_concrete(cand, nc);
        if (nc <= cur_cost) {
            TraceInfo ti2;
            if (build_trace_info(cand, ti2)) {
                prog = cand;
                cur_cost = nc;
                ti = ti2;
            }
        }
    }
    cur_cost = dp_interval_repack_concrete(prog, cur_cost);
    return prog;
}

// ============================================================================
// Main 4-Family Replica-Exchange Parallel Tempering Engine
// ============================================================================
struct BasinRecord {
    int cost;
    int family_id;
    std::string family_name;
    uint64_t basin_sig;
    int n_copies;
    int n_balanced;
    int dead_A32;
    int dead_B32;
    std::array<uint8_t, 64> prod_rank; // rank 0..63 of each (r,k,j) product
    ConcreteProg prog;
};

static std::array<uint8_t, 64> extract_prod_rank(const ConcreteProg& p, const TraceInfo& ti) {
    std::array<uint8_t, 64> rk{};
    int nm = 0;
    for (int i = 0; i < p.n_ops; ++i) {
        if (p.ops[i].kind == OP_MUL && nm < 64) {
            uint16_t st = ti.sem_tag[32 + i];
            int c = subsum_cell(st);
            int k = __builtin_ctz(static_cast<unsigned>(subsum_mask(st)));
            int pid = ((c >> 2) << 4) | (k << 2) | (c & 3);
            rk[pid] = static_cast<uint8_t>(nm++);
        }
    }
    return rk;
}

static int prod_rank_l1_dist(const std::array<uint8_t, 64>& a, const std::array<uint8_t, 64>& b) {
    int d = 0;
    for (int i = 0; i < 64; ++i) d += std::abs(static_cast<int>(a[i]) - static_cast<int>(b[i]));
    return d;
}

int main(int argc, char** argv) {
    int num_threads = NUM_REPLICAS;
    double wall_seconds = 84.0;
    fs::path out_pool_dir;
    fs::path out_summary_path;
    fs::path out_best_candidate;

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--threads" && i + 1 < argc) {
            num_threads = std::clamp(std::atoi(argv[++i]), 1, NUM_REPLICAS);
        } else if (arg == "--seconds" && i + 1 < argc) {
            wall_seconds = std::max(4.0, std::atof(argv[++i]));
        } else if (arg == "--out-pool-dir" && i + 1 < argc) {
            out_pool_dir = argv[++i];
        } else if (arg == "--out-summary" && i + 1 < argc) {
            out_summary_path = argv[++i];
        } else if (arg == "--out-best" && i + 1 < argc) {
            out_best_candidate = argv[++i];
        }
    }

    fs::path work_dir = fs::absolute(fs::path(argv[0])).parent_path();
    if (!fs::exists(work_dir)) work_dir = fs::current_path();
    fs::path attempt_dir = work_dir.parent_path();
    if (out_pool_dir.empty()) out_pool_dir = work_dir / "pt_basins";
    if (out_summary_path.empty()) out_summary_path = work_dir / "pt_summary.json";
    if (out_best_candidate.empty()) out_best_candidate = attempt_dir / "candidate" / "best_4x4.ir";

    fs::create_directories(out_pool_dir);
    omp_set_num_threads(num_threads);

    // Geometric temperature ladder T in [0.15 .. 3.50] across 6 replicas
    std::array<double, NUM_REPLICAS> TEMPS{};
    std::array<double, NUM_REPLICAS> BETAS{};
    for (int r = 0; r < NUM_REPLICAS; ++r) {
        double frac = (NUM_REPLICAS > 1) ? (static_cast<double>(r) / (NUM_REPLICAS - 1)) : 0.0;
        TEMPS[r] = 0.15 * std::pow(3.50 / 0.15, frac);
        BETAS[r] = 1.0 / TEMPS[r];
    }

    static const std::array<std::string, 4> FAM_NAMES = {
        "fam_morton_2x2",
        "fam_outer_k",
        "fam_col_hybrid",
        "fam_greedy_lookahead"
    };

    std::cout << "[from_scratch_pt] ZERO external IRs loaded! Pure de-novo synthesis + Parallel Tempering\n"
              << "[from_scratch_pt] threads=" << num_threads << " | total_budget=" << wall_seconds
              << "s (" << (wall_seconds / 4.0) << "s x 4 topology families)\n"
              << "[from_scratch_pt] T ladder: [";
    for (int r = 0; r < NUM_REPLICAS; ++r) {
        if (r) std::cout << ", ";
        std::cout << std::fixed << std::setprecision(3) << TEMPS[r];
    }
    std::cout << "]\n" << std::flush;

    std::mutex pool_mtx;
    std::vector<BasinRecord> all_basins;
    int global_best_cost = INF_COST;
    ConcreteProg global_best_prog{};
    std::string global_best_fam;

    auto record_basin = [&](const ConcreteProg& p, int cost, int fam_id) {
        TraceInfo ti;
        if (!build_trace_info(p, ti)) return;
        uint64_t bsig = contraction_basin_signature(p, ti);
        int dA = 0, dB = 0;
        count_dead_inputs_at_mul32(p, ti, dA, dB);
        int bal = count_balanced_trees_concrete(p, ti);
        auto prk = extract_prod_rank(p, ti);

        std::lock_guard<std::mutex> lk(pool_mtx);
        if (cost < global_best_cost) {
            std::string ir = emit_concrete_ir(p);
            int ver = score_4x4_exact(ir);
            if (ver == cost) {
                global_best_cost = cost;
                global_best_prog = p;
                global_best_fam = FAM_NAMES[fam_id];
                std::cout << "  *** [DE-NOVO BEST] cost=" << cost
                          << " (PolyZ=" << ver << ") family=" << FAM_NAMES[fam_id]
                          << " | copies=" << ti.n_copies << " | (2+2)=" << bal
                          << " | dead@32=(A:" << dA << ",B:" << dB << ") ***\n" << std::flush;
                if (cost < 667) {
                    fs::path tmp_p = out_best_candidate;
                    tmp_p += ".tmp";
                    {
                        std::ofstream ofs(tmp_p);
                        ofs << ir;
                    }
                    fs::rename(tmp_p, out_best_candidate);
                    std::ofstream ofs2(work_dir / ("breakthrough_" + std::to_string(cost) + ".ir"));
                    ofs2 << ir;
                }
            }
        }

        // Update existing entry if same contraction basin sig, else insert
        for (auto& rec : all_basins) {
            if (rec.basin_sig == bsig) {
                if (cost < rec.cost) {
                    rec = BasinRecord{cost, fam_id, FAM_NAMES[fam_id], bsig, ti.n_copies, bal, dA, dB, prk, p};
                }
                return;
            }
        }
        if (all_basins.size() < 320) {
            all_basins.push_back(BasinRecord{cost, fam_id, FAM_NAMES[fam_id], bsig, ti.n_copies, bal, dA, dB, prk, p});
        } else {
            // Replace worst basin of the same family (or overall worst if family has > 32)
            int worst_i = -1, worst_c = -1;
            for (int i = 0; i < static_cast<int>(all_basins.size()); ++i) {
                if (all_basins[i].family_id == fam_id && all_basins[i].cost > worst_c) {
                    worst_c = all_basins[i].cost;
                    worst_i = i;
                }
            }
            if (worst_i < 0) {
                for (int i = 0; i < static_cast<int>(all_basins.size()); ++i) {
                    if (all_basins[i].cost > worst_c) {
                        worst_c = all_basins[i].cost;
                        worst_i = i;
                    }
                }
            }
            if (worst_i >= 0 && cost < worst_c) {
                all_basins[worst_i] = BasinRecord{cost, fam_id, FAM_NAMES[fam_id], bsig, ti.n_copies, bal, dA, dB, prk, p};
            }
        }
    };

    struct FamilyStats {
        int init_zero_copy_best = INF_COST;
        int init_staged_best = INF_COST;
        int pt_best = INF_COST;
        uint64_t evals = 0;
        uint64_t valid = 0;
        uint64_t accepts = 0;
        uint64_t neutral = 0;
        uint64_t macro_swaps = 0;
        uint64_t splits = 0;
        uint64_t coalesces = 0;
        uint64_t exch_tries = 0;
        uint64_t exch_accs = 0;
        std::array<uint64_t, NUM_REPLICAS - 1> pair_tries{};
        std::array<uint64_t, NUM_REPLICAS - 1> pair_accs{};
    };
    std::array<FamilyStats, 4> fam_stats{};

    auto t_global_start = std::chrono::steady_clock::now();
    const double per_fam_seconds = wall_seconds / 4.0;

    for (int fam_id = 0; fam_id < 4; ++fam_id) {
        auto t_fam_start = std::chrono::steady_clock::now();
        FamilyStats& fs_cur = fam_stats[fam_id];

        struct RepState {
            ConcreteProg prog;
            TraceInfo ti;
            int cost;
            ConcreteProg best_prog;
            int best_cost;
        };
        std::array<RepState, NUM_REPLICAS> reps{};

        // Synthesize 6 de-novo replicas for this topology family
        for (int r = 0; r < NUM_REPLICAS; ++r) {
            Rng init_rng(0x2026112700150000ULL + static_cast<uint64_t>(fam_id * 97 + r * 13));
            std::array<MulTriple, 64> muls{};
            std::array<int, 16> tree_ids{};
            if (fam_id == 0) gen_family_morton_2x2(r, muls, tree_ids);
            else if (fam_id == 1) gen_family_outer_k(r, muls, tree_ids);
            else if (fam_id == 2) gen_family_col_hybrid(r, muls, tree_ids);
            else gen_family_greedy_lookahead(r, init_rng, muls, tree_ids);

            int zc_cost = INF_COST;
            ConcreteProg cp = compile_from_scratch(muls, tree_ids, init_rng, zc_cost);
            int sc = eval_and_verify_classical(cp);
            int ver = score_4x4_exact(emit_concrete_ir(cp));
            if (sc != ver || ver <= 0) {
                std::cerr << "[FATAL] Verifier mismatch on synthesized seed fam=" << fam_id
                          << " rep=" << r << " fast=" << sc << " poly=" << ver << "\n";
                return 1;
            }
            fs_cur.init_zero_copy_best = std::min(fs_cur.init_zero_copy_best, zc_cost);
            fs_cur.init_staged_best = std::min(fs_cur.init_staged_best, sc);
            fs_cur.pt_best = std::min(fs_cur.pt_best, sc);

            reps[r].prog = cp;
            build_trace_info(cp, reps[r].ti);
            reps[r].cost = sc;
            reps[r].best_prog = cp;
            reps[r].best_cost = sc;
            record_basin(cp, sc, fam_id);
        }

        std::cout << "\n[Family " << fam_id << ": " << FAM_NAMES[fam_id] << "] "
                  << "0-copy_best=" << fs_cur.init_zero_copy_best
                  << " | staged_seed_best=" << fs_cur.init_staged_best
                  << " | running " << num_threads << "-replica PT for "
                  << std::fixed << std::setprecision(1) << per_fam_seconds << "s...\n" << std::flush;

        std::atomic<int> fam_best_atomic{fs_cur.pt_best};
        bool stop_flag = false;
        uint64_t round_idx = 0;
        Rng exch_rng(0xdeadbeefcafebabeULL ^ (static_cast<uint64_t>(fam_id) << 32));

        #pragma omp parallel num_threads(num_threads)
        {
            const int tid = omp_get_thread_num();
            Rng rng(0x3389515f60a2473cULL + static_cast<uint64_t>(fam_id * 1009 + tid * 7919));

            uint64_t loc_evals = 0, loc_valid = 0, loc_acc = 0, loc_neut = 0;
            uint64_t loc_macro = 0, loc_splits = 0, loc_coal = 0;

            while (true) {
                // If num_threads == NUM_REPLICAS (6), each thread owns replica tid;
                // if fewer threads were requested, loop over assigned replicas.
                for (int r = tid; r < NUM_REPLICAS; r += num_threads) {
                    RepState& st = reps[r];
                    const double temp = TEMPS[r];
                    const int base_max_a = (r % 2 == 0) ? 36 : 38;

                    for (int s = 0; s < EXCHANGE_STEPS; ++s) {
                        ConcreteProg cand = st.prog;
                        int max_a = (rng.bounded(4) == 0) ? 36 : base_max_a;
                        bool mutated = false;
                        bool was_macro = false, was_split = false, was_coal = false;

                        uint32_t mv = rng.bounded(100);
                        // Hotter replicas devote slightly higher budget to global macro-block contraction swaps!
                        const uint32_t macro_thresh = (r >= 3) ? 14 : 7;

                        if (mv < macro_thresh) {
                            mutated = mut_macro_block_contraction_swap(cand, st.ti, rng, max_a);
                            was_macro = mutated;
                        } else if (mv < macro_thresh + 7) {
                            mutated = mut_contraction_swap(cand, st.ti, rng, max_a);
                        } else if (mv < 36) {
                            mutated = mut_recolor_def(cand, st.ti, rng, max_a);
                        } else if (mv < 51) {
                            mutated = mut_kempe_ssa(cand, st.ti, rng, max_a);
                        } else if (mv < 60) {
                            mutated = mut_input_home_swap(cand, st.ti, rng, max_a);
                        } else if (mv < 72) {
                            mutated = mut_topo_shift(cand, st.ti, rng, max_a);
                        } else if (mv < 83) {
                            mutated = mut_insert_copy(cand, st.ti, rng, max_a);
                            was_split = mutated;
                        } else if (mv < 92) {
                            mutated = mut_delete_copy(cand, st.ti, rng, max_a);
                            was_coal = mutated;
                        } else {
                            mutated = mut_rotate_add_tree(cand, st.ti, rng, max_a);
                        }

                        if (!mutated) continue;
                        ++loc_evals;

                        int new_cost = eval_and_verify_classical(cand);
                        if (new_cost >= INF_COST) continue;
                        ++loc_valid;

                        // On macro-block / contraction / copy / tree moves, apply fast DP interval repack (~1.5us)
                        // so every new topology is judged at its true tier-allocated cost!
                        if (mv < macro_thresh + 7 || mv >= 72) {
                            if (was_macro || new_cost > st.cost || rng.bounded(3) == 0) {
                                new_cost = dp_interval_repack_concrete(cand, new_cost);
                            }
                        }

                        int delta = new_cost - st.cost;
                        // Gentle energy ceiling relative to family best so hot replicas stay in overlapping Boltzmann band
                        int fbest = fam_best_atomic.load(std::memory_order_relaxed);
                        int soft_cap = fbest + 8 + 4 * r;

                        bool accept = false;
                        if (delta <= 0) {
                            accept = true;
                        } else if (new_cost <= soft_cap && delta < 24) {
                            if (rng.uniform01() < std::exp(-static_cast<double>(delta) / temp)) {
                                accept = true;
                            }
                        }

                        if (accept) {
                            TraceInfo next_ti;
                            if (!build_trace_info(cand, next_ti)) continue;
                            st.prog = cand;
                            st.cost = new_cost;
                            st.ti = next_ti;
                            ++loc_acc;
                            if (delta == 0) ++loc_neut;
                            if (was_macro) ++loc_macro;
                            if (was_split) ++loc_splits;
                            if (was_coal) ++loc_coal;

                            if (st.cost <= fbest + 3) {
                                ConcreteProg clean = st.prog;
                                reroute_to_cheapest_replicas(clean);
                                int cc = eval_and_verify_classical(clean);
                                if (cc < INF_COST && cc <= st.cost) {
                                    if (cc <= fbest + 1) cc = dp_interval_repack_concrete(clean, cc, /*full_polish=*/true);
                                    if (cc < st.cost) {
                                        TraceInfo cti;
                                        if (build_trace_info(clean, cti)) {
                                            st.prog = clean;
                                            st.cost = cc;
                                            st.ti = cti;
                                        }
                                    }
                                    if (cc <= fbest + 2) {
                                        record_basin(clean, cc, fam_id);
                                    }
                                    int prev = fam_best_atomic.load(std::memory_order_relaxed);
                                    while (cc < prev && !fam_best_atomic.compare_exchange_weak(prev, cc)) {}
                                }
                            }
                            if (st.cost <= st.best_cost) {
                                st.best_prog = st.prog;
                                st.best_cost = st.cost;
                            }
                        }
                    }

                    // Periodic replica polish right before replica-exchange check so energies reflect true SSA quality
                    if ((round_idx & 3ULL) == 0ULL) {
                        ConcreteProg pol = st.prog;
                        reroute_to_cheapest_replicas(pol);
                        int pc = eval_and_verify_classical(pol);
                        if (pc < INF_COST) {
                            pc = dp_interval_repack_concrete(pol, pc, /*full_polish=*/((round_idx & 15ULL) == 0ULL));
                            if (pc <= st.cost) {
                                TraceInfo pti;
                                if (build_trace_info(pol, pti)) {
                                    st.prog = pol;
                                    st.cost = pc;
                                    st.ti = pti;
                                    int fbest = fam_best_atomic.load(std::memory_order_relaxed);
                                    if (pc <= fbest + 3) record_basin(pol, pc, fam_id);
                                    int prev = fam_best_atomic.load(std::memory_order_relaxed);
                                    while (pc < prev && !fam_best_atomic.compare_exchange_weak(prev, pc)) {}
                                }
                            }
                        }
                    }
                }

                #pragma omp barrier

                #pragma omp single
                {
                    // Metropolis Replica Exchange across adjacent temperature pairs every 2,000 steps!
                    int parity = static_cast<int>(round_idx & 1ULL);
                    for (int a = parity; a + 1 < NUM_REPLICAS; a += 2) {
                        int b = a + 1;
                        fs_cur.exch_tries++;
                        fs_cur.pair_tries[a]++;
                        int Ea = reps[a].cost;
                        int Eb = reps[b].cost;
                        // BETAS[a] > BETAS[b]: if Eb <= Ea, log_alpha >= 0 -> accept with prob 1!
                        double log_alpha = (BETAS[a] - BETAS[b]) * static_cast<double>(Ea - Eb);
                        if (log_alpha >= 0.0 || exch_rng.uniform01() < std::exp(log_alpha)) {
                            std::swap(reps[a].prog, reps[b].prog);
                            std::swap(reps[a].ti, reps[b].ti);
                            std::swap(reps[a].cost, reps[b].cost);
                            fs_cur.exch_accs++;
                            fs_cur.pair_accs[a]++;
                        }
                    }

                    ++round_idx;
                    double elapsed_fam = std::chrono::duration<double>(
                        std::chrono::steady_clock::now() - t_fam_start).count();
                    if (elapsed_fam >= per_fam_seconds) {
                        stop_flag = true;
                    }
                }

                #pragma omp barrier
                if (stop_flag) break;
            }

            #pragma omp critical
            {
                fs_cur.evals += loc_evals;
                fs_cur.valid += loc_valid;
                fs_cur.accepts += loc_acc;
                fs_cur.neutral += loc_neut;
                fs_cur.macro_swaps += loc_macro;
                fs_cur.splits += loc_splits;
                fs_cur.coalesces += loc_coal;
            }
        } // end omp parallel

        fs_cur.pt_best = std::min(fs_cur.pt_best, fam_best_atomic.load());
        for (int r = 0; r < NUM_REPLICAS; ++r) {
            record_basin(reps[r].best_prog, reps[r].best_cost, fam_id);
            record_basin(reps[r].prog, reps[r].cost, fam_id);
        }

        double dt_fam = std::chrono::duration<double>(
            std::chrono::steady_clock::now() - t_fam_start).count();
        double exch_rate = 100.0 * static_cast<double>(fs_cur.exch_accs) / std::max<uint64_t>(1, fs_cur.exch_tries);
        std::cout << "[Family " << fam_id << ": " << FAM_NAMES[fam_id] << " DONE in "
                  << std::fixed << std::setprecision(2) << dt_fam << "s] "
                  << "pt_best=" << fs_cur.pt_best
                  << " | evals=" << (fs_cur.evals / 1e6) << "M (" << (fs_cur.evals / std::max(0.01, dt_fam) / 1e6) << " M/s)"
                  << " | macro_acc=" << fs_cur.macro_swaps
                  << " | splits=" << fs_cur.splits << " | coal=" << fs_cur.coalesces
                  << " | PT_swap=" << fs_cur.exch_accs << "/" << fs_cur.exch_tries
                  << " (" << std::setprecision(1) << exch_rate << "%)\n" << std::flush;
    }

    // Select Top 24 Distinct Topological Basin Winners (guaranteeing up to 5 per family first for diversity,
    // then filling remaining slots up to 24 with best global distinct contraction basins!)
    std::sort(all_basins.begin(), all_basins.end(), [](const BasinRecord& a, const BasinRecord& b) {
        if (a.cost != b.cost) return a.cost < b.cost;
        return a.basin_sig < b.basin_sig;
    });

    std::vector<BasinRecord> selected;
    std::unordered_set<uint64_t> used_sigs;
    auto is_far_from_selected = [&](const BasinRecord& cand, int min_l1) -> bool {
        for (const auto& s : selected) {
            if (prod_rank_l1_dist(cand.prod_rank, s.prod_rank) < min_l1) return false;
        }
        return true;
    };

    // Pass 1: Guarantee up to 5 genuinely distinct contraction basins (L1 >= 64) per family
    for (int f = 0; f < 4; ++f) {
        int taken_f = 0;
        for (const auto& rec : all_basins) {
            if (rec.family_id == f && !used_sigs.count(rec.basin_sig) && is_far_from_selected(rec, 64)) {
                used_sigs.insert(rec.basin_sig);
                selected.push_back(rec);
                if (++taken_f >= 5) break;
            }
        }
    }
    // Pass 2: Fill up to 24 with global best distinct contraction basins (L1 >= 64, then fallback >= 16)
    for (int min_l1 : {64, 24, 1}) {
        for (const auto& rec : all_basins) {
            if (selected.size() >= 24) break;
            if (!used_sigs.count(rec.basin_sig) && is_far_from_selected(rec, min_l1)) {
                used_sigs.insert(rec.basin_sig);
                selected.push_back(rec);
            }
        }
    }
    std::sort(selected.begin(), selected.end(), [](const BasinRecord& a, const BasinRecord& b) {
        if (a.cost != b.cost) return a.cost < b.cost;
        return a.family_id < b.family_id;
    });

    for (const auto& entry : fs::directory_iterator(out_pool_dir)) {
        if (entry.is_regular_file() && entry.path().extension() == ".ir") {
            fs::remove(entry.path());
        }
    }

    int dumped = 0;
    for (size_t i = 0; i < selected.size() && dumped < 24; ++i) {
        std::string ir = emit_concrete_ir(selected[i].prog);
        int ver = score_4x4_exact(ir);
        if (ver != selected[i].cost) continue;
        char fname[160];
        std::snprintf(
            fname, sizeof(fname),
            "basin_%02d_%s_sc%d_cp%d_bal%d_dA%d_dB%d.ir",
            dumped, selected[i].family_name.c_str(), ver,
            selected[i].n_copies, selected[i].n_balanced,
            selected[i].dead_A32, selected[i].dead_B32
        );
        std::ofstream ofs(out_pool_dir / fname);
        ofs << ir;
        dumped++;
    }

    double total_dt = std::chrono::duration<double>(
        std::chrono::steady_clock::now() - t_global_start).count();
    uint64_t sum_evals = 0, sum_macro = 0, sum_splits = 0, sum_coal = 0, sum_ex_t = 0, sum_ex_a = 0;
    for (int f = 0; f < 4; ++f) {
        sum_evals += fam_stats[f].evals;
        sum_macro += fam_stats[f].macro_swaps;
        sum_splits += fam_stats[f].splits;
        sum_coal += fam_stats[f].coalesces;
        sum_ex_t += fam_stats[f].exch_tries;
        sum_ex_a += fam_stats[f].exch_accs;
    }

    // Write structured JSON summary for polish_basins.py & REPORT.md
    {
        std::ofstream jfs(out_summary_path);
        jfs << "{\n"
            << "  \"wall_seconds\": " << std::fixed << std::setprecision(3) << total_dt << ",\n"
            << "  \"threads\": " << num_threads << ",\n"
            << "  \"global_de_novo_pt_best\": " << global_best_cost << ",\n"
            << "  \"global_best_family\": \"" << global_best_fam << "\",\n"
            << "  \"total_evals\": " << sum_evals << ",\n"
            << "  \"total_macro_swaps_accepted\": " << sum_macro << ",\n"
            << "  \"total_splits_accepted\": " << sum_splits << ",\n"
            << "  \"total_coalesces_accepted\": " << sum_coal << ",\n"
            << "  \"total_pt_swaps_accepted\": " << sum_ex_a << ",\n"
            << "  \"total_pt_swaps_attempted\": " << sum_ex_t << ",\n"
            << "  \"dumped_distinct_basins\": " << dumped << ",\n"
            << "  \"families\": [\n";
        for (int f = 0; f < 4; ++f) {
            const auto& st = fam_stats[f];
            jfs << "    {\n"
                << "      \"id\": " << f << ",\n"
                << "      \"name\": \"" << FAM_NAMES[f] << "\",\n"
                << "      \"zero_copy_best\": " << st.init_zero_copy_best << ",\n"
                << "      \"staged_init_best\": " << st.init_staged_best << ",\n"
                << "      \"pt_best\": " << st.pt_best << ",\n"
                << "      \"evals\": " << st.evals << ",\n"
                << "      \"macro_swaps\": " << st.macro_swaps << ",\n"
                << "      \"splits\": " << st.splits << ",\n"
                << "      \"coalesces\": " << st.coalesces << ",\n"
                << "      \"pt_exch_acc\": " << st.exch_accs << ",\n"
                << "      \"pt_exch_try\": " << st.exch_tries << "\n"
                << "    }" << (f < 3 ? "," : "") << "\n";
        }
        jfs << "  ]\n}\n";
    }

    std::cout << "\n[from_scratch_pt SUMMARY] wall=" << std::fixed << std::setprecision(2) << total_dt
              << "s | total_evals=" << sum_evals << " (" << (sum_evals / std::max(0.01, total_dt) / 1e6) << " M/s)"
              << " | global_de_novo_best=" << global_best_cost << " (" << global_best_fam << ")"
              << " | exported_basins=" << dumped << "\n" << std::flush;
    return 0;
}
