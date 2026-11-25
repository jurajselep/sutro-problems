// High-throughput C++20 Multi-Threaded Joint SA + Ruin-and-Recreate Optimizer
// for 4x4 Matrix Multiplication under the Simplified Dally v0 Model.
//
// Compile & run (inside attempt work/ directory):
//   g++ -O3 -march=native -std=c++20 -fopenmp joint_sa_relays.cpp -o joint_sa_relays
//   OMP_NUM_THREADS=10 ./joint_sa_relays --seconds 300 \
//     --out ../candidate/best_4x4.ir \
//     --seeds ../candidate/best_4x4.ir neutral_667_free11.ir \
//             ../../../../matmul/submissions/best_675.ir \
//             ../../../../matmul/submissions/best_681.ir

#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <mutex>
#include <numeric>
#include <omp.h>
#include <random>
#include <sstream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <vector>

namespace {

inline int addr_cost(int a) {
    if (a < 1) throw std::runtime_error("non-positive address");
    int r = 0;
    while ((r + 1) * (r + 1) <= a - 1) ++r;
    return r + 1;
}

inline int tier_cap(int t) { return 2 * t - 1; }
inline int tier_lo(int t) { return (t - 1) * (t - 1) + 1; }

// ---------------------------------------------------------------------------
// Exact Symbolic Degree-<=2 Verifier over Z[x_0..x_31] (bit-exact to matmul.py)
// ---------------------------------------------------------------------------
struct Poly {
    int64_t c0 = 0;
    std::array<int64_t, 32> c1{};
    std::array<int64_t, 528> c2{};

    static inline int idx2(int u, int v) {
        if (u > v) std::swap(u, v);
        return u * 32 - (u * (u - 1)) / 2 + (v - u);
    }

    int max_deg() const {
        for (int64_t x : c2)
            if (x != 0) return 2;
        for (int64_t x : c1)
            if (x != 0) return 1;
        if (c0 != 0) return 0;
        return -1;
    }

    bool operator==(const Poly& o) const {
        return c0 == o.c0 && c1 == o.c1 && c2 == o.c2;
    }
};

Poly poly_add(const Poly& a, const Poly& b, int64_t sign = 1) {
    Poly r = a;
    r.c0 += sign * b.c0;
    for (int i = 0; i < 32; ++i) r.c1[i] += sign * b.c1[i];
    for (int i = 0; i < 528; ++i) r.c2[i] += sign * b.c2[i];
    return r;
}

Poly poly_mul(const Poly& a, const Poly& b) {
    int da = a.max_deg(), db = b.max_deg();
    if (da < 0 || db < 0) return Poly{};
    if (da + db > 2) throw std::runtime_error("degree > 2 in mul");
    Poly r{};
    r.c0 = a.c0 * b.c0;
    if (a.c0 != 0) {
        for (int i = 0; i < 32; ++i) r.c1[i] += a.c0 * b.c1[i];
        for (int i = 0; i < 528; ++i) r.c2[i] += a.c0 * b.c2[i];
    }
    if (b.c0 != 0) {
        for (int i = 0; i < 32; ++i) r.c1[i] += b.c0 * a.c1[i];
        for (int i = 0; i < 528; ++i) r.c2[i] += b.c0 * a.c2[i];
    }
    for (int u = 0; u < 32; ++u) {
        if (a.c1[u] == 0) continue;
        for (int v = 0; v < 32; ++v) {
            if (b.c1[v] == 0) continue;
            r.c2[Poly::idx2(u, v)] += a.c1[u] * b.c1[v];
        }
    }
    return r;
}

enum class OpKind : uint8_t { COPY = 0, ADD = 1, SUB = 2, MUL = 3 };

struct PhysIR {
    std::array<int, 32> inputs{};
    struct Instr {
        OpKind kind;
        int dst, s1, s2;
    };
    std::vector<Instr> ops;
    std::array<int, 16> outputs{};
};

std::string trim(const std::string& s) {
    size_t a = s.find_first_not_of(" \t\r\n");
    if (a == std::string::npos) return "";
    size_t b = s.find_last_not_of(" \t\r\n");
    return s.substr(a, b - a + 1);
}

std::vector<int> parse_ints_csv(const std::string& s) {
    std::vector<int> out;
    std::stringstream ss(s);
    std::string tok;
    while (std::getline(ss, tok, ',')) {
        out.push_back(std::stoi(trim(tok)));
    }
    return out;
}

PhysIR parse_ir_text(const std::string& text) {
    std::string norm = text;
    for (char& c : norm)
        if (c == ';') c = '\n';
    std::stringstream ss(norm);
    std::string ln;
    std::vector<std::string> lines;
    while (std::getline(ss, ln)) {
        ln = trim(ln);
        if (!ln.empty()) lines.push_back(ln);
    }
    if (lines.size() < 2) throw std::runtime_error("IR too short");
    auto in_v = parse_ints_csv(lines.front());
    auto out_v = parse_ints_csv(lines.back());
    if (in_v.size() != 32 || out_v.size() != 16)
        throw std::runtime_error("expected 32 inputs and 16 outputs");
    PhysIR ir;
    for (int i = 0; i < 32; ++i) ir.inputs[i] = in_v[i];
    for (int i = 0; i < 16; ++i) ir.outputs[i] = out_v[i];
    for (size_t i = 1; i + 1 < lines.size(); ++i) {
        const std::string& l = lines[i];
        size_t sp = l.find(' ');
        if (sp == std::string::npos) throw std::runtime_error("bad op: " + l);
        std::string head = l.substr(0, sp);
        auto oprs = parse_ints_csv(l.substr(sp + 1));
        PhysIR::Instr ins{};
        if (head == "copy") {
            if (oprs.size() != 2) throw std::runtime_error("bad copy");
            ins = {OpKind::COPY, oprs[0], oprs[1], -1};
        } else {
            OpKind k = OpKind::ADD;
            if (head == "add") k = OpKind::ADD;
            else if (head == "sub") k = OpKind::SUB;
            else if (head == "mul") k = OpKind::MUL;
            else throw std::runtime_error("unknown op: " + head);
            if (oprs.size() == 3) ins = {k, oprs[0], oprs[1], oprs[2]};
            else if (oprs.size() == 2) ins = {k, oprs[0], oprs[0], oprs[1]};
            else throw std::runtime_error("bad binary arity");
        }
        ir.ops.push_back(ins);
    }
    return ir;
}

int score_4x4_exact(const std::string& ir_text) {
    PhysIR ir = parse_ir_text(ir_text);
    std::unordered_map<int, Poly> mem;
    for (int i = 0; i < 32; ++i) {
        if (ir.inputs[i] < 1) throw std::runtime_error("input addr < 1");
        if (mem.count(ir.inputs[i])) throw std::runtime_error("duplicate input addr");
        Poly p{};
        p.c1[i] = 1;
        mem[ir.inputs[i]] = p;
    }
    int cost = 0;
    for (const auto& ins : ir.ops) {
        if (ins.dst < 1) throw std::runtime_error("dst < 1");
        if (ins.kind == OpKind::COPY) {
            auto it = mem.find(ins.s1);
            if (it == mem.end()) throw std::runtime_error("uninit copy src");
            cost += addr_cost(ins.s1);
            Poly val = it->second;
            mem[ins.dst] = val;
        } else {
            auto it1 = mem.find(ins.s1);
            auto it2 = mem.find(ins.s2);
            if (it1 == mem.end() || it2 == mem.end())
                throw std::runtime_error("uninit binary src");
            cost += addr_cost(ins.s1) + addr_cost(ins.s2);
            Poly val;
            if (ins.kind == OpKind::ADD) val = poly_add(it1->second, it2->second, 1);
            else if (ins.kind == OpKind::SUB) val = poly_add(it1->second, it2->second, -1);
            else val = poly_mul(it1->second, it2->second);
            mem[ins.dst] = val;
        }
    }
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            int out_a = ir.outputs[i * 4 + j];
            auto it = mem.find(out_a);
            if (it == mem.end()) throw std::runtime_error("unwritten output");
            cost += addr_cost(out_a);
            Poly exp{};
            for (int k = 0; k < 4; ++k) {
                exp.c2[Poly::idx2(i * 4 + k, 16 + k * 4 + j)] = 1;
            }
            if (!(it->second == exp)) {
                throw std::runtime_error("symbolic polynomial mismatch at output");
            }
        }
    }
    return cost;
}

// ---------------------------------------------------------------------------
// Strict SSA + Copy-Relay DAG Representation
// ---------------------------------------------------------------------------
struct SSAOp {
    OpKind kind;
    int s1;
    int s2;  // -1 for COPY
};

struct SSATrace {
    std::vector<SSAOp> ops;           // op i defines SSA value (32 + i)
    std::array<int, 16> out_vals{};   // SSA value IDs of the 16 outputs

    int num_vals() const { return 32 + static_cast<int>(ops.size()); }

    int root_val(int v) const {
        while (v >= 32 && ops[v - 32].kind == OpKind::COPY) {
            v = ops[v - 32].s1;
        }
        return v;
    }

    void remove_dead_copies() {
        while (true) {
            int M = static_cast<int>(ops.size());
            int V = 32 + M;
            std::vector<int> rc(V, 0);
            for (const auto& op : ops) {
                rc[op.s1]++;
                if (op.s2 >= 0) rc[op.s2]++;
            }
            for (int ov : out_vals) rc[ov]++;

            int kill_idx = -1;
            for (int i = M - 1; i >= 0; --i) {
                if (ops[i].kind == OpKind::COPY && rc[32 + i] == 0) {
                    kill_idx = i;
                    break;
                }
            }
            if (kill_idx < 0) break;

            std::vector<int> remap(V, -1);
            for (int v = 0; v < 32; ++v) remap[v] = v;
            int nxt = 32;
            std::vector<SSAOp> nops;
            nops.reserve(M - 1);
            for (int i = 0; i < M; ++i) {
                if (i == kill_idx) continue;
                SSAOp op = ops[i];
                op.s1 = remap[op.s1];
                if (op.s2 >= 0) op.s2 = remap[op.s2];
                remap[32 + i] = nxt++;
                nops.push_back(op);
            }
            for (int& ov : out_vals) ov = remap[ov];
            ops.swap(nops);
        }
    }
};

SSATrace ir_to_ssa(const PhysIR& ir) {
    SSATrace tr;
    std::unordered_map<int, int> cur;
    for (int i = 0; i < 32; ++i) cur[ir.inputs[i]] = i;
    tr.ops.reserve(ir.ops.size());
    for (const auto& ins : ir.ops) {
        int id = 32 + static_cast<int>(tr.ops.size());
        if (ins.kind == OpKind::COPY) {
            tr.ops.push_back({OpKind::COPY, cur.at(ins.s1), -1});
        } else {
            tr.ops.push_back({ins.kind, cur.at(ins.s1), cur.at(ins.s2)});
        }
        cur[ins.dst] = id;
    }
    for (int k = 0; k < 16; ++k) tr.out_vals[k] = cur.at(ir.outputs[k]);
    return tr;
}

std::string emit_ssa_ir(const SSATrace& tr, const std::vector<int>& assign) {
    std::ostringstream oss;
    for (int i = 0; i < 32; ++i) {
        if (i) oss << ',';
        oss << assign[i];
    }
    oss << '\n';
    for (size_t i = 0; i < tr.ops.size(); ++i) {
        const auto& op = tr.ops[i];
        int d = assign[32 + i];
        if (op.kind == OpKind::COPY) {
            oss << "copy " << d << ',' << assign[op.s1] << '\n';
        } else {
            const char* name = (op.kind == OpKind::ADD)   ? "add "
                               : (op.kind == OpKind::SUB) ? "sub "
                                                          : "mul ";
            oss << name << d << ',' << assign[op.s1] << ',' << assign[op.s2] << '\n';
        }
    }
    for (int k = 0; k < 16; ++k) {
        if (k) oss << ',';
        oss << assign[tr.out_vals[k]];
    }
    oss << '\n';
    return oss.str();
}

// ---------------------------------------------------------------------------
// Exact Liveness + DP Chain + Exact 2-Tier Consecutive-Ones Min-Cost Flow
// ---------------------------------------------------------------------------
struct IntervalInfo {
    int M;
    int V;
    std::vector<int> birth;  // -1 for inputs, i for op i
    std::vector<int> end;    // gap occupancy: birth[v] < g <= end[v], g in 0..M
    std::vector<int> reads;
};

IntervalInfo build_intervals(const SSATrace& tr) {
    IntervalInfo info;
    info.M = static_cast<int>(tr.ops.size());
    info.V = 32 + info.M;
    info.birth.assign(info.V, 0);
    info.end.assign(info.V, 0);
    info.reads.assign(info.V, 0);

    for (int v = 0; v < 32; ++v) {
        info.birth[v] = -1;
        info.end[v] = 0;  // occupies at least gap 0 so all 32 inputs stay distinct
    }
    for (int i = 0; i < info.M; ++i) {
        int v = 32 + i;
        info.birth[v] = i;
        info.end[v] = i + 1;
        const auto& op = tr.ops[i];
        info.reads[op.s1]++;
        info.end[op.s1] = std::max(info.end[op.s1], i);
        if (op.s2 >= 0) {
            info.reads[op.s2]++;
            info.end[op.s2] = std::max(info.end[op.s2], i);
        }
    }
    for (int ov : tr.out_vals) {
        info.reads[ov]++;
        info.end[ov] = info.M;
    }
    return info;
}

// Initial DP max-weight compatible interval chains (gives strong feasible start)
void allocate_dp_chains_init(const IntervalInfo& info, std::vector<int>& addr_out) {
    addr_out.assign(info.V, 0);
    struct Item {
        int b, e, r, v;
    };
    std::vector<Item> rem;
    rem.reserve(info.V);
    for (int v = 0; v < info.V; ++v) {
        rem.push_back({info.birth[v], info.end[v], info.reads[v], v});
    }
    std::sort(rem.begin(), rem.end(), [](const Item& x, const Item& y) {
        if (x.e != y.e) return x.e < y.e;
        if ((x.e - x.b) != (y.e - y.b)) return (x.e - x.b) < (y.e - y.b);
        return x.r > y.r;
    });

    int next_addr = 1;
    std::vector<int> dp, prev_idx;
    std::vector<uint8_t> take, used;
    std::vector<int> ends;
    while (!rem.empty()) {
        int K = static_cast<int>(rem.size());
        ends.resize(K);
        for (int i = 0; i < K; ++i) ends[i] = rem[i].e;
        dp.assign(K + 1, 0);
        prev_idx.assign(K, 0);
        take.assign(K, 0);

        for (int i = 1; i <= K; ++i) {
            int b = rem[i - 1].b;
            // Compatible iff prev.e <= cur.b (since occupancy is (b, e])
            int j = static_cast<int>(
                std::upper_bound(ends.begin(), ends.begin() + (i - 1), b) - ends.begin());
            int cand = dp[j] + rem[i - 1].r * 1024 + 1;  // tie-break pack dead intervals too
            if (cand >= dp[i - 1]) {
                dp[i] = cand;
                take[i - 1] = 1;
                prev_idx[i - 1] = j;
            } else {
                dp[i] = dp[i - 1];
            }
        }
        used.assign(K, 0);
        int cur = K;
        while (cur > 0) {
            int cand = dp[prev_idx[cur - 1]] + rem[cur - 1].r * 1024 + 1;
            if (take[cur - 1] && cand >= dp[cur - 1]) {
                used[cur - 1] = 1;
                addr_out[rem[cur - 1].v] = next_addr;
                cur = prev_idx[cur - 1];
            } else {
                --cur;
            }
        }
        std::vector<Item> nrem;
        nrem.reserve(K);
        for (int i = 0; i < K; ++i)
            if (!used[i]) nrem.push_back(rem[i]);
        rem.swap(nrem);
        ++next_addr;
    }
}

// Exact 2-tier min-cost circulation negative-cycle canceler on consecutive-ones graph
bool improve_two_tiers(const IntervalInfo& info, int t1, int t2,
                       std::vector<int>& tier_of,
                       std::vector<std::array<int, 10>>& occ) {
    const int N = info.M + 2;  // nodes 0 .. M+1
    const int c1 = tier_cap(t1);
    const int c2 = tier_cap(t2);
    const int dt = t2 - t1;

    struct Edge {
        int u, v, cost, val_id;  // val_id >= 0 for interval flip, -1 for gap edge
    };
    bool any_improved = false;

    while (true) {
        std::vector<Edge> edges;
        edges.reserve(2 * (info.M + 1) + info.V);

        for (int g = 0; g <= info.M; ++g) {
            if (occ[g][t1] < c1) edges.push_back({g + 1, g, 0, -1});
            if (occ[g][t2] < c2) edges.push_back({g, g + 1, 0, -1});
        }
        for (int val = 0; val < info.V; ++val) {
            int tv = tier_of[val];
            if (tv == t2) {
                edges.push_back({info.birth[val] + 1, info.end[val] + 1,
                                 -dt * info.reads[val], val});
            } else if (tv == t1) {
                edges.push_back({info.end[val] + 1, info.birth[val] + 1,
                                 +dt * info.reads[val], val});
            }
        }

        // Bellman-Ford for negative cycle detection
        std::vector<int> dist(N, 0);
        std::vector<int> par_node(N, -1);
        std::vector<int> par_edge(N, -1);
        int last_upd = -1;
        for (int iter = 0; iter < N; ++iter) {
            last_upd = -1;
            bool chg = false;
            for (int ei = 0; ei < static_cast<int>(edges.size()); ++ei) {
                const auto& e = edges[ei];
                if (dist[e.u] + e.cost < dist[e.v]) {
                    dist[e.v] = dist[e.u] + e.cost;
                    par_node[e.v] = e.u;
                    par_edge[e.v] = ei;
                    last_upd = e.v;
                    chg = true;
                }
            }
            if (!chg) break;
        }
        if (last_upd == -1) break;

        int x = last_upd;
        for (int i = 0; i < N; ++i) x = par_node[x];

        // Extract simple negative cycle and verify disjointness of interval edges
        std::vector<int> cyc_edges;
        int cur = x;
        do {
            int ei = par_edge[cur];
            cyc_edges.push_back(ei);
            cur = par_node[cur];
        } while (cur != x);

        // Apply flips provisionally and check capacity constraints
        std::vector<int> flipped;
        for (int ei : cyc_edges) {
            int vid = edges[ei].val_id;
            if (vid >= 0) flipped.push_back(vid);
        }
        std::sort(flipped.begin(), flipped.end());
        bool dup = false;
        for (size_t i = 1; i < flipped.size(); ++i)
            if (flipped[i] == flipped[i - 1]) dup = true;
        if (dup || flipped.empty()) break;

        for (int vid : flipped) {
            int old_t = tier_of[vid];
            int new_t = (old_t == t1) ? t2 : t1;
            tier_of[vid] = new_t;
            for (int g = info.birth[vid] + 1; g <= info.end[vid]; ++g) {
                occ[g][old_t]--;
                occ[g][new_t]++;
            }
        }
        bool ok = true;
        for (int g = 0; g <= info.M; ++g) {
            if (occ[g][t1] > c1 || occ[g][t2] > c2) {
                ok = false;
                break;
            }
        }
        if (!ok) {
            // Rollback if multi-unit gap edge was traversed twice in cycle
            for (int vid : flipped) {
                int cur_t = tier_of[vid];
                int prev_t = (cur_t == t1) ? t2 : t1;
                tier_of[vid] = prev_t;
                for (int g = info.birth[vid] + 1; g <= info.end[vid]; ++g) {
                    occ[g][cur_t]--;
                    occ[g][prev_t]++;
                }
            }
            break;
        }
        any_improved = true;
    }
    return any_improved;
}

int allocate_exact_flow(const SSATrace& tr, std::vector<int>& assign_out,
                        bool full_pairs = true) {
    IntervalInfo info = build_intervals(tr);
    allocate_dp_chains_init(info, assign_out);

    int max_t = 7;
    std::vector<int> tier_of(info.V, 1);
    for (int v = 0; v < info.V; ++v) {
        int t = addr_cost(assign_out[v]);
        if (t > 9) t = 9;
        max_t = std::max(max_t, t);
        tier_of[v] = t;
    }

    std::vector<std::array<int, 10>> occ(info.M + 1);
    for (auto& a : occ) a.fill(0);
    for (int v = 0; v < info.V; ++v) {
        int t = tier_of[v];
        for (int g = info.birth[v] + 1; g <= info.end[v]; ++g) occ[g][t]++;
    }

    int rounds = full_pairs ? 3 : 1;
    for (int r = 0; r < rounds; ++r) {
        bool chg = false;
        for (int t1 = 1; t1 < max_t; ++t1) {
            chg |= improve_two_tiers(info, t1, t1 + 1, tier_of, occ);
        }
        if (full_pairs) {
            for (int span = 2; span <= 4; ++span) {
                for (int t1 = 1; t1 + span <= max_t; ++t1) {
                    chg |= improve_two_tiers(info, t1, t1 + span, tier_of, occ);
                }
            }
        }
        if (!chg) break;
    }

    // Exact chordal greedy interval coloring within each tier
    assign_out.assign(info.V, 0);
    for (int t = 1; t <= max_t; ++t) {
        std::vector<int> vs;
        for (int v = 0; v < info.V; ++v)
            if (tier_of[v] == t) vs.push_back(v);
        if (vs.empty()) continue;
        std::sort(vs.begin(), vs.end(), [&](int a, int b) {
            if (info.birth[a] != info.birth[b]) return info.birth[a] < info.birth[b];
            return info.end[a] < info.end[b];
        });
        int lo = tier_lo(t);
        int cap = tier_cap(t);
        std::vector<int> slot_end(cap, -2);
        for (int v : vs) {
            int chosen = -1;
            for (int s = 0; s < cap; ++s) {
                if (slot_end[s] <= info.birth[v]) {
                    chosen = s;
                    break;
                }
            }
            if (chosen < 0) throw std::runtime_error("chordal coloring overflow");
            slot_end[chosen] = info.end[v];
            assign_out[v] = lo + chosen;
        }
    }

    int total = 0;
    for (int v = 0; v < info.V; ++v) {
        total += info.reads[v] * tier_of[v];
    }
    return total;
}

// ---------------------------------------------------------------------------
// Equivalence-Preserving Schedule, Relay-Copy & Reduction-Tree Mutations
// ---------------------------------------------------------------------------

// 1. Dependency-safe single-instruction topological slide
bool mutate_slide_op(SSATrace& tr, std::mt19937_64& rng) {
    int M = static_cast<int>(tr.ops.size());
    if (M <= 2) return false;
    std::uniform_int_distribution<int> pick_op(0, M - 1);
    int idx = pick_op(rng);
    int val = 32 + idx;

    int lo = 0;
    if (tr.ops[idx].s1 >= 32) lo = std::max(lo, (tr.ops[idx].s1 - 32) + 1);
    if (tr.ops[idx].s2 >= 32) lo = std::max(lo, (tr.ops[idx].s2 - 32) + 1);

    int hi = M - 1;
    for (int j = idx + 1; j < M; ++j) {
        if (tr.ops[j].s1 == val || tr.ops[j].s2 == val) {
            hi = j - 1;
            break;
        }
    }
    if (lo >= hi) return false;

    std::uniform_int_distribution<int> pick_pos(lo, hi);
    int dst = pick_pos(rng);
    if (dst == idx) {
        dst = (idx > lo) ? idx - 1 : idx + 1;
    }

    std::vector<int> order;
    order.reserve(M);
    for (int i = 0; i < M; ++i)
        if (i != idx) order.push_back(i);
    order.insert(order.begin() + dst, idx);

    std::vector<int> remap(32 + M);
    for (int v = 0; v < 32; ++v) remap[v] = v;
    for (int ni = 0; ni < M; ++ni) remap[32 + order[ni]] = 32 + ni;

    std::vector<SSAOp> nops(M);
    for (int ni = 0; ni < M; ++ni) {
        SSAOp op = tr.ops[order[ni]];
        op.s1 = remap[op.s1];
        if (op.s2 >= 0) op.s2 = remap[op.s2];
        nops[ni] = op;
    }
    for (int& ov : tr.out_vals) ov = remap[ov];
    tr.ops.swap(nops);
    return true;
}

// 2. Insert a staging, evacuation, or multi-hop relay COPY
bool mutate_insert_relay(SSATrace& tr, std::mt19937_64& rng) {
    int M = static_cast<int>(tr.ops.size());
    if (M > 148) return false;  // cap excessive copy bloat
    int V = 32 + M;

    std::vector<std::vector<int>> users(V);
    for (int i = 0; i < M; ++i) {
        users[tr.ops[i].s1].push_back(i);
        if (tr.ops[i].s2 >= 0 && tr.ops[i].s2 != tr.ops[i].s1)
            users[tr.ops[i].s2].push_back(i);
    }

    std::vector<int> cands;
    for (int v = 0; v < V; ++v) {
        if (users[v].size() >= 2 || (v < 32 && !users[v].empty())) {
            cands.push_back(v);
        }
    }
    if (cands.empty()) return false;

    int src_v = cands[std::uniform_int_distribution<size_t>(0, cands.size() - 1)(rng)];
    const auto& ulist = users[src_v];
    int b = (src_v < 32) ? -1 : (src_v - 32);

    // Choose window [u_start .. u_end] of users to redirect to the new copy
    size_t u0 = 0, u1 = ulist.size() - 1;
    if (ulist.size() >= 2) {
        std::uniform_int_distribution<size_t> d0(0, ulist.size() - 1);
        u0 = d0(rng);
        std::uniform_int_distribution<size_t> d1(u0, ulist.size() - 1);
        u1 = d1(rng);
        // Often take suffix (evacuation) or contiguous cluster (staging)
        if ((rng() & 1) == 0) u1 = ulist.size() - 1;
    }

    int first_user_op = ulist[u0];
    if (b + 1 > first_user_op) return false;

    // Place COPY either right after birth (evacuation) or JIT before first_user_op (staging)
    int ins_pos = first_user_op;
    uint64_t mode = rng() % 3;
    if (mode == 0) {
        ins_pos = b + 1;
    } else if (mode == 1) {
        ins_pos = first_user_op;
    } else {
        ins_pos = std::uniform_int_distribution<int>(b + 1, first_user_op)(rng);
    }

    std::vector<uint8_t> redirect_op(M, 0);
    for (size_t k = u0; k <= u1; ++k) redirect_op[ulist[k]] = 1;

    // Build new ops with inserted COPY at ins_pos
    std::vector<int> remap(V);
    for (int v = 0; v < 32; ++v) remap[v] = v;
    for (int i = 0; i < M; ++i) {
        remap[32 + i] = 32 + (i >= ins_pos ? i + 1 : i);
    }
    int new_copy_val = 32 + ins_pos;
    int mapped_src = remap[src_v];

    std::vector<SSAOp> nops;
    nops.reserve(M + 1);
    for (int i = 0; i <= M; ++i) {
        if (i == ins_pos) {
            nops.push_back({OpKind::COPY, mapped_src, -1});
        }
        if (i < M) {
            SSAOp op = tr.ops[i];
            op.s1 = remap[op.s1];
            if (op.s2 >= 0) op.s2 = remap[op.s2];
            if (redirect_op[i]) {
                if (op.s1 == mapped_src) op.s1 = new_copy_val;
                if (op.s2 == mapped_src) op.s2 = new_copy_val;
            }
            nops.push_back(op);
        }
    }
    for (int& ov : tr.out_vals) {
        ov = remap[ov];
        if (ov == mapped_src && u1 == ulist.size() - 1 && (rng() & 1)) {
            ov = new_copy_val;
        }
    }
    tr.ops.swap(nops);
    return true;
}

// 3. Delete a COPY or retarget an operand among equivalent multi-hop replicas
bool mutate_delete_or_retarget_relay(SSATrace& tr, std::mt19937_64& rng) {
    int M = static_cast<int>(tr.ops.size());
    if ((rng() % 3) == 0) {
        // Delete a random COPY and redirect its users to its source
        std::vector<int> copies;
        for (int i = 0; i < M; ++i)
            if (tr.ops[i].kind == OpKind::COPY) copies.push_back(i);
        if (copies.empty()) return false;
        int cidx = copies[std::uniform_int_distribution<size_t>(0, copies.size() - 1)(rng)];
        int cval = 32 + cidx;
        int src = tr.ops[cidx].s1;
        for (auto& op : tr.ops) {
            if (op.s1 == cval) op.s1 = src;
            if (op.s2 == cval) op.s2 = src;
        }
        for (int& ov : tr.out_vals)
            if (ov == cval) ov = src;
        tr.remove_dead_copies();
        return true;
    } else {
        // Retarget one operand of an op (including COPY->COPY multi-hop chains!)
        // to another already-born value with the exact same root_val
        int V = 32 + M;
        std::vector<int> roots(V);
        for (int v = 0; v < V; ++v) roots[v] = tr.root_val(v);

        std::unordered_map<int, std::vector<int>> fam;
        for (int v = 0; v < V; ++v) fam[roots[v]].push_back(v);

        std::vector<std::pair<int, int>> sites;  // (op_idx, slot 0 or 1)
        for (int i = 0; i < M; ++i) {
            int r1 = roots[tr.ops[i].s1];
            if (fam[r1].size() >= 2) sites.push_back({i, 0});
            if (tr.ops[i].s2 >= 0) {
                int r2 = roots[tr.ops[i].s2];
                if (fam[r2].size() >= 2) sites.push_back({i, 1});
            }
        }
        if (sites.empty()) return false;
        auto [op_i, slot] =
            sites[std::uniform_int_distribution<size_t>(0, sites.size() - 1)(rng)];
        int cur_v = (slot == 0) ? tr.ops[op_i].s1 : tr.ops[op_i].s2;
        int r = roots[cur_v];

        std::vector<int> alts;
        for (int cand : fam[r]) {
            int b = (cand < 32) ? -1 : (cand - 32);
            if (b < op_i && cand != cur_v) alts.push_back(cand);
        }
        if (alts.empty()) return false;
        int chosen = alts[std::uniform_int_distribution<size_t>(0, alts.size() - 1)(rng)];
        if (slot == 0) tr.ops[op_i].s1 = chosen;
        else tr.ops[op_i].s2 = chosen;
        tr.remove_dead_copies();
        return true;
    }
}

// 4. Associative & Commutative Reduction-Tree Rewrite (all 15 binary trees per output,
//    including (2+2) balanced trees and chain reorderings!)
bool mutate_reduction_tree(SSATrace& tr, std::mt19937_64& rng) {
    int M = static_cast<int>(tr.ops.size());
    int V = 32 + M;
    std::vector<int> rc(V, 0);
    for (const auto& op : tr.ops) {
        rc[op.s1]++;
        if (op.s2 >= 0) rc[op.s2]++;
    }
    for (int ov : tr.out_vals) rc[ov]++;

    int out_k = std::uniform_int_distribution<int>(0, 15)(rng);
    int top_v = tr.out_vals[out_k];
    if (top_v < 32 || tr.ops[top_v - 32].kind != OpKind::ADD || rc[top_v] != 1)
        return false;

    // Collect the 3 single-consumer ADD nodes and 4 leaf values
    std::vector<int> add_ops;
    std::vector<int> leaves;
    std::vector<int> stk = {top_v};
    while (!stk.empty()) {
        int v = stk.back();
        stk.pop_back();
        if (v >= 32 && tr.ops[v - 32].kind == OpKind::ADD &&
            (v == top_v || rc[v] == 1) && add_ops.size() < 3) {
            add_ops.push_back(v - 32);
            stk.push_back(tr.ops[v - 32].s1);
            stk.push_back(tr.ops[v - 32].s2);
        } else {
            leaves.push_back(v);
        }
    }
    if (add_ops.size() != 3 || leaves.size() != 4) return false;

    // Remove the 3 old ADD ops from the trace
    std::vector<uint8_t> is_removed(M, 0);
    for (int idx : add_ops) is_removed[idx] = 1;

    std::vector<int> remap(V, -1);
    for (int v = 0; v < 32; ++v) remap[v] = v;
    std::vector<SSAOp> base_ops;
    base_ops.reserve(M);
    for (int i = 0; i < M; ++i) {
        if (is_removed[i]) continue;
        int nid = 32 + static_cast<int>(base_ops.size());
        SSAOp op = tr.ops[i];
        op.s1 = remap[op.s1];
        if (op.s2 >= 0) op.s2 = remap[op.s2];
        remap[32 + i] = nid;
        base_ops.push_back(op);
    }
    std::array<int, 16> base_outs = tr.out_vals;
    for (int k = 0; k < 16; ++k) {
        if (k != out_k) base_outs[k] = remap[base_outs[k]];
    }
    for (int& lf : leaves) lf = remap[lf];

    // Shuffle the 4 leaves and choose either:
    //   - Balanced (2+2) tree: (leaves[0]+leaves[1]) + (leaves[2]+leaves[3])  [50% prob]
    //   - Chain ((leaves[0]+leaves[1])+leaves[2])+leaves[3]                   [50% prob]
    std::shuffle(leaves.begin(), leaves.end(), rng);
    bool balanced = (rng() & 1) != 0;

    auto insert_op_at = [&](int pos, SSAOp new_op, std::vector<int>& tracked) -> int {
        int curM = static_cast<int>(base_ops.size());
        std::vector<int> mp(32 + curM);
        for (int v = 0; v < 32; ++v) mp[v] = v;
        for (int i = 0; i < curM; ++i) mp[32 + i] = 32 + (i >= pos ? i + 1 : i);

        new_op.s1 = mp[new_op.s1];
        if (new_op.s2 >= 0) new_op.s2 = mp[new_op.s2];
        for (int i = 0; i < curM; ++i) {
            base_ops[i].s1 = mp[base_ops[i].s1];
            if (base_ops[i].s2 >= 0) base_ops[i].s2 = mp[base_ops[i].s2];
        }
        for (int k = 0; k < 16; ++k)
            if (k != out_k) base_outs[k] = mp[base_outs[k]];
        for (int& tv : tracked) tv = mp[tv];

        base_ops.insert(base_ops.begin() + pos, new_op);
        return 32 + pos;
    };

    auto pick_add_pos = [&](int a, int b_val, bool is_final) -> int {
        int curM = static_cast<int>(base_ops.size());
        int lo = std::max((a < 32 ? -1 : a - 32), (b_val < 32 ? -1 : b_val - 32)) + 1;
        if (!is_final || (rng() % 3) != 0) {
            // Place eagerly right after second operand is born (frees registers fast!)
            int jitter = std::min(curM, lo + static_cast<int>(rng() % 3));
            return std::uniform_int_distribution<int>(lo, jitter)(rng);
        }
        return std::uniform_int_distribution<int>(lo, curM)(rng);
    };

    if (balanced) {
        // Sort pairs by birth so early pair reduces as soon as ready
        std::sort(leaves.begin(), leaves.end());
        if ((rng() & 3) != 0) {
            // 75% pair (earliest two) + (latest two); 25% random pairing
        } else {
            std::shuffle(leaves.begin(), leaves.end(), rng);
        }
        int p1 = pick_add_pos(leaves[0], leaves[1], false);
        int s01 = insert_op_at(p1, {OpKind::ADD, leaves[0], leaves[1]}, leaves);

        std::vector<int> trk = {s01, leaves[2], leaves[3]};
        int p2 = pick_add_pos(trk[1], trk[2], false);
        int s23 = insert_op_at(p2, {OpKind::ADD, trk[1], trk[2]}, trk);
        s01 = trk[0];

        std::vector<int> trk2 = {s01, s23};
        int p3 = pick_add_pos(trk2[0], trk2[1], true);
        if (rng() & 1) std::swap(trk2[0], trk2[1]);
        int fin = insert_op_at(p3, {OpKind::ADD, trk2[0], trk2[1]}, trk2);
        base_outs[out_k] = fin;
    } else {
        std::sort(leaves.begin(), leaves.end());
        if ((rng() % 3) == 0) std::shuffle(leaves.begin(), leaves.end(), rng);

        int p1 = pick_add_pos(leaves[0], leaves[1], false);
        int s1 = insert_op_at(p1, {OpKind::ADD, leaves[0], leaves[1]}, leaves);

        std::vector<int> trk = {s1, leaves[2], leaves[3]};
        int p2 = pick_add_pos(trk[0], trk[1], false);
        int a1 = trk[0], b1 = trk[1];
        if (rng() & 1) std::swap(a1, b1);
        int s2 = insert_op_at(p2, {OpKind::ADD, a1, b1}, trk);

        std::vector<int> trk2 = {s2, trk[2]};
        int p3 = pick_add_pos(trk2[0], trk2[1], true);
        int a2 = trk2[0], b2 = trk2[1];
        if (rng() & 1) std::swap(a2, b2);
        int fin = insert_op_at(p3, {OpKind::ADD, a2, b2}, trk2);
        base_outs[out_k] = fin;
    }

    tr.ops.swap(base_ops);
    tr.out_vals = base_outs;
    return true;
}

// 5. Matrix Index Symmetry Permutation (relabelling i, k, j or transpose)
void permute_symmetry(SSATrace& tr, std::mt19937_64& rng) {
    std::array<int, 4> pi = {0, 1, 2, 3}, pk = {0, 1, 2, 3}, pj = {0, 1, 2, 3};
    std::shuffle(pi.begin(), pi.end(), rng);
    std::shuffle(pk.begin(), pk.end(), rng);
    std::shuffle(pj.begin(), pj.end(), rng);
    bool do_trans = (rng() & 1) != 0;

    // Map new input index [0..31] <- old input index [0..31]
    // Wait: if op reads old input `old_in`, in the relabeled schedule it reads `new_in[old_in]`!
    std::array<int, 32> in_map{};
    for (int i = 0; i < 4; ++i) {
        for (int k = 0; k < 4; ++k) {
            int old_a = i * 4 + k;
            int old_b = 16 + k * 4 + i;  // note: loop below sets B properly
            (void)old_b;
            if (!do_trans) {
                in_map[old_a] = pi[i] * 4 + pk[k];
            } else {
                // C^T = B^T A^T: old A[i,k] becomes B'[pk[k], pi[i]]
                in_map[old_a] = 16 + pk[k] * 4 + pi[i];
            }
        }
    }
    for (int k = 0; k < 4; ++k) {
        for (int j = 0; j < 4; ++j) {
            int old_b = 16 + k * 4 + j;
            if (!do_trans) {
                in_map[old_b] = 16 + pk[k] * 4 + pj[j];
            } else {
                in_map[old_b] = pj[j] * 4 + pk[k];
            }
        }
    }

    for (auto& op : tr.ops) {
        if (op.s1 < 32) op.s1 = in_map[op.s1];
        if (op.s2 >= 0 && op.s2 < 32) op.s2 = in_map[op.s2];
    }
    std::array<int, 16> new_outs{};
    for (int i = 0; i < 4; ++i) {
        for (int j = 0; j < 4; ++j) {
            int old_c = i * 4 + j;
            int new_c = (!do_trans) ? (pi[i] * 4 + pj[j]) : (pj[j] * 4 + pi[i]);
            new_outs[new_c] = tr.out_vals[old_c];
        }
    }
    tr.out_vals = new_outs;
}

// 6. Ruin-and-Recreate macro move (strips a subset of relays, shuffles trees & slides ops,
//    and re-inserts fresh multi-hop staging/evacuation copies)
void ruin_and_recreate(SSATrace& tr, std::mt19937_64& rng) {
    int n_del = std::uniform_int_distribution<int>(1, 4)(rng);
    for (int k = 0; k < n_del; ++k) mutate_delete_or_retarget_relay(tr, rng);
    int n_tree = std::uniform_int_distribution<int>(1, 3)(rng);
    for (int k = 0; k < n_tree; ++k) mutate_reduction_tree(tr, rng);
    int n_slide = std::uniform_int_distribution<int>(4, 12)(rng);
    for (int k = 0; k < n_slide; ++k) mutate_slide_op(tr, rng);
    int n_ins = std::uniform_int_distribution<int>(1, 4)(rng);
    for (int k = 0; k < n_ins; ++k) mutate_insert_relay(tr, rng);
}

// Fresh 2x2 micro-tiled contraction constructor for diversity
SSATrace build_fresh_2x2_blocked(std::mt19937_64& rng) {
    SSATrace tr;
    std::array<int, 2> bi_ord = {0, 1}, bj_ord = {0, 1};
    if (rng() & 1) std::swap(bi_ord[0], bi_ord[1]);
    if (rng() & 1) std::swap(bj_ord[0], bj_ord[1]);

    std::array<std::vector<int>, 16> prod_terms;
    for (int bi : bi_ord) {
        for (int bj : bj_ord) {
            std::array<int, 4> k_ord = {0, 1, 2, 3};
            std::shuffle(k_ord.begin(), k_ord.end(), rng);
            for (int k : k_ord) {
                // Stage A[2*bi, k] or B[k, 2*bj] into scratch via COPY
                int a0 = (2 * bi) * 4 + k;
                int a1 = (2 * bi + 1) * 4 + k;
                int b0 = 16 + k * 4 + (2 * bj);
                int b1 = 16 + k * 4 + (2 * bj + 1);

                int sa0 = 32 + static_cast<int>(tr.ops.size());
                tr.ops.push_back({OpKind::COPY, a0, -1});
                int sb0 = 32 + static_cast<int>(tr.ops.size());
                tr.ops.push_back({OpKind::COPY, b0, -1});

                auto emit_mul = [&](int u, int v, int ci, int cj) {
                    int pid = 32 + static_cast<int>(tr.ops.size());
                    tr.ops.push_back({OpKind::MUL, u, v});
                    prod_terms[ci * 4 + cj].push_back(pid);
                    int sz = static_cast<int>(prod_terms[ci * 4 + cj].size());
                    if (sz >= 2) {
                        int x = prod_terms[ci * 4 + cj][sz - 2];
                        int y = prod_terms[ci * 4 + cj][sz - 1];
                        int aid = 32 + static_cast<int>(tr.ops.size());
                        tr.ops.push_back({OpKind::ADD, x, y});
                        prod_terms[ci * 4 + cj][sz - 1] = aid;
                    }
                };
                emit_mul(sa0, sb0, 2 * bi, 2 * bj);
                emit_mul(sa0, b1, 2 * bi, 2 * bj + 1);
                emit_mul(a1, sb0, 2 * bi + 1, 2 * bj);
                emit_mul(a1, b1, 2 * bi + 1, 2 * bj + 1);
            }
        }
    }
    for (int c = 0; c < 16; ++c) tr.out_vals[c] = prod_terms[c].back();
    permute_symmetry(tr, rng);
    return tr;
}

}  // namespace

int main(int argc, char** argv) {
    double wall_seconds = 300.0;
    std::string out_path = "../candidate/best_4x4.ir";
    std::string pool_dir = "candidates_pool";
    std::vector<std::string> seed_paths;

    for (int i = 1; i < argc; ++i) {
        std::string arg = argv[i];
        if (arg == "--seconds" && i + 1 < argc) {
            wall_seconds = std::stod(argv[++i]);
        } else if (arg == "--out" && i + 1 < argc) {
            out_path = argv[++i];
        } else if (arg == "--pool" && i + 1 < argc) {
            pool_dir = argv[++i];
        } else if (arg == "--seeds") {
            while (i + 1 < argc && std::string(argv[i + 1]).rfind("--", 0) != 0) {
                seed_paths.push_back(argv[++i]);
            }
        }
    }
    if (seed_paths.empty()) {
        seed_paths = {
            "../candidate/best_4x4.ir",
            "neutral_667_free11.ir",
            "../../../../matmul/submissions/best_675.ir",
            "../../../../matmul/submissions/best_681.ir",
        };
    }

    std::vector<SSATrace> seeds;
    int global_best_score = 1'000'000;
    std::string global_best_ir;

    for (const auto& sp : seed_paths) {
        std::ifstream ifs(sp);
        if (!ifs) continue;
        std::string txt((std::istreambuf_iterator<char>(ifs)),
                        std::istreambuf_iterator<char>());
        int sc = score_4x4_exact(txt);
        PhysIR pir = parse_ir_text(txt);
        SSATrace ssa = ir_to_ssa(pir);
        std::vector<int> asgn;
        int flow_sc = allocate_exact_flow(ssa, asgn, true);
        std::string re_ir = emit_ssa_ir(ssa, asgn);
        int ver_sc = score_4x4_exact(re_ir);
        std::cout << "[seed] " << sp << " orig=" << sc << " pair_flow=" << flow_sc
                  << " verified=" << ver_sc << " ops=" << ssa.ops.size() << "\n";
        seeds.push_back(ssa);
        if (sc < global_best_score) {
            global_best_score = sc;
            global_best_ir = txt;
        }
        if (ver_sc < global_best_score) {
            global_best_score = ver_sc;
            global_best_ir = re_ir;
        }
    }
    if (seeds.empty()) {
        std::cerr << "No valid seed IR files found.\n";
        return 1;
    }

    std::mutex best_mtx;
    std::atomic<int> atomic_best{global_best_score};
    std::atomic<uint64_t> total_evals{0};
    std::atomic<uint64_t> neutral_accepts{0};
    int dump_counter = 0;

    auto t_start = std::chrono::steady_clock::now();

    #pragma omp parallel
    {
        int tid = omp_get_thread_num();
        int nthreads = omp_get_num_threads();
        std::mt19937_64 rng(0x9E3779B97F4A7C15ULL ^ (static_cast<uint64_t>(tid + 1) * 13371337ULL));

        // Diversify thread starting points: 70% best_667/neutral_667, 20% 675/681, 10% fresh 2x2
        SSATrace cur;
        if (tid == nthreads - 1 && nthreads >= 4) {
            cur = build_fresh_2x2_blocked(rng);
        } else {
            cur = seeds[tid % seeds.size()];
            if (tid >= static_cast<int>(seeds.size())) {
                permute_symmetry(cur, rng);
            }
        }

        std::vector<int> cur_asgn, cand_asgn;
        int cur_cost = allocate_exact_flow(cur, cur_asgn, true);
        SSATrace thread_best = cur;
        int thread_best_cost = cur_cost;

        uint64_t local_evals = 0;
        uint64_t stagnation = 0;
        std::uniform_real_distribution<double> uni(0.0, 1.0);

        while (true) {
            if ((local_evals & 63) == 0) {
                double elapsed = std::chrono::duration<double>(
                                     std::chrono::steady_clock::now() - t_start)
                                     .count();
                if (elapsed >= wall_seconds) break;
            }

            double progress = std::chrono::duration<double>(
                                  std::chrono::steady_clock::now() - t_start)
                                  .count() /
                              wall_seconds;
            // Cyclic reheating SA schedule with low-temperature neutral plateaus
            double phase = std::fmod(progress * 6.0 + 0.13 * tid, 1.0);
            double temp = 2.8 * std::pow(0.04 / 2.8, phase);

            SSATrace cand = cur;
            bool ok = false;
            uint64_t r = rng() % 100;
            if (r < 34) {
                ok = mutate_slide_op(cand, rng);
                if (rng() & 1) ok |= mutate_slide_op(cand, rng);
            } else if (r < 56) {
                ok = mutate_insert_relay(cand, rng);
            } else if (r < 78) {
                ok = mutate_delete_or_retarget_relay(cand, rng);
            } else if (r < 95) {
                ok = mutate_reduction_tree(cand, rng);
            } else {
                ruin_and_recreate(cand, rng);
                ok = true;
            }
            if (!ok) continue;

            // Fast adjacent-tier flow screen; run full multi-span flow if promising
            int cand_cost = allocate_exact_flow(cand, cand_asgn, false);
            if (cand_cost <= cur_cost + 2 || cand_cost <= atomic_best.load() + 3) {
                cand_cost = allocate_exact_flow(cand, cand_asgn, true);
            }
            ++local_evals;
            total_evals.fetch_add(1, std::memory_order_relaxed);

            int delta = cand_cost - cur_cost;
            // Crucial: accept ALL equal-cost (delta == 0) moves to traverse capacity plateaus!
            bool accept = (delta <= 0) || (uni(rng) < std::exp(-delta / temp));
            if (accept) {
                if (delta == 0) neutral_accepts.fetch_add(1, std::memory_order_relaxed);
                cur = std::move(cand);
                cur_cost = cand_cost;

                if (cur_cost <= atomic_best.load(std::memory_order_relaxed)) {
                    std::string ir_str = emit_ssa_ir(cur, cand_asgn);
                    int verified = score_4x4_exact(ir_str);
                    std::lock_guard<std::mutex> lk(best_mtx);
                    if (verified < global_best_score) {
                        global_best_score = verified;
                        global_best_ir = ir_str;
                        atomic_best.store(verified, std::memory_order_relaxed);
                        std::cout << "[NEW RECORD!] tid=" << tid << " verified_score=" << verified
                                  << " ops=" << cur.ops.size()
                                  << " evals=" << total_evals.load() << std::endl;
                        if (verified < 667) {
                            std::ofstream ofs(out_path);
                            ofs << ir_str;
                        }
                    } else if (verified <= global_best_score + 1 && dump_counter < 32) {
                        // Save diverse near-optimal SSA traces for Python exact MILP polish
                        std::ofstream pofs("pool_cand_" + std::to_string(dump_counter++) + "_" +
                                           std::to_string(verified) + ".ir");
                        if (pofs) pofs << ir_str;
                    }
                }
                if (cur_cost < thread_best_cost) {
                    thread_best = cur;
                    thread_best_cost = cur_cost;
                    stagnation = 0;
                } else {
                    ++stagnation;
                }
            } else {
                ++stagnation;
            }

            // Re-seed & ruin-and-recreate if stagnant
            if (stagnation > 2500) {
                cur = (rng() & 1) ? thread_best : seeds[rng() % seeds.size()];
                if ((rng() % 3) == 0) permute_symmetry(cur, rng);
                ruin_and_recreate(cur, rng);
                cur_cost = allocate_exact_flow(cur, cur_asgn, true);
                stagnation = 0;
            }
        }
    }

    std::cout << "Done. total_evals=" << total_evals.load()
              << " neutral_accepts=" << neutral_accepts.load()
              << " best_verified_score=" << global_best_score << "\n";
    return 0;
}
