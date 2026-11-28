#pragma once
// A paired packet changes priorities on two disjoint instruction subsets, then
// lifts the priorities to a legal SSA order before assigning physical addresses.
#define main earlier_search_main
#include "../../attempt_0055_ub_temper_restart_certified_666/work/search.cpp"
#undef main

using Order = std::string;
Order arithmetic_order(const ConcreteProg& p, const TraceInfo& t) {
    Order key;
    for (int i = 0; i < p.n_ops; ++i) {
        if (p.ops[i].kind == OP_COPY) continue;
        auto tag = t.sem_tag[32+i];
        key.push_back(static_cast<char>(tag & 255));
        key.push_back(static_cast<char>(tag >> 8));
    }
    return key;
}

struct Move {
    int mode, first, second, displacement, width, route;
};
struct Frame {
    std::vector<SsaNode> ops;
    std::vector<int> users[MAX_VALS];
    std::vector<int> stages;
    explicit Frame(const ConcreteProg& p, const TraceInfo& t) {
        for (int i = 0; i < p.n_ops; ++i) {
            auto op = p.ops[i];
            int x = t.op_s1_ssa[i], y = t.op_s2_ssa[i];
            ops.push_back({op.kind, 32+i, x, y, op.dst});
            users[x].push_back(i);
            if (y >= 0) users[y].push_back(i);
            if (op.kind == OP_COPY) stages.push_back(i);
        }
    }
};

bool packet(const ConcreteProg& p, const TraceInfo& t, const Frame& f,
            Move m, Rng& rng, ConcreteProg& out) {
    const int n = p.n_ops;
    auto ops = f.ops;
    std::array<int,MAX_OPS> priority{}, permutation{};
    std::iota(permutation.begin(), permutation.begin()+n, 0);
    for (int i = 0; i < n; ++i) priority[i] = 64*i;
    auto shift = [&](int at, int delta, int width) {
        for (int i = at; i < std::min(at+width, n); ++i) priority[i] += 64*delta+1;
    };
    if (m.mode == 0 || m.mode == 3) {
        shift(m.first, m.displacement, m.width);
        if (m.second >= 0) shift(m.second, -m.displacement, m.width);
    } else if (m.mode == 1 || m.mode == 4) {
        // Pull a reader set with its stage, in opposite directions at the two cuts.
        auto move_stage = [&](int stage, int d) {
            shift(stage,d,1);
            for (int use : f.users[32+stage]) shift(use,d,1);
        };
        move_stage(m.first, m.displacement);
        if (m.second >= 0) move_stage(m.second, -m.displacement);
    } else {
        // Carry a reduction with its prerequisite and retime a distant stage.
        shift(m.first,m.displacement,1);
        if (ops[m.first].kind == OP_ADD) {
            int a = (m.route & 1) ? ops[m.first].s1_vid : ops[m.first].s2_vid;
            if (a >= 32) shift(a-32,m.displacement,1);
        }
        if (m.second >= 0) shift(m.second,-m.displacement,1);
    }
    std::sort(permutation.begin(), permutation.begin()+n, [&](int a, int b) {
        return priority[a] != priority[b] ? priority[a] < priority[b] : a < b;
    });
    std::array<int,MAX_VALS> position;
    position.fill(-2);
    std::fill_n(position.begin(),32,-1);
    std::vector<SsaNode> ordered;
    ordered.reserve(n);
    // Edges are fixed except when the routed policy transfers a read to an
    // already available equal-tag input replica.
    auto source = [&](int s) {
        if (s < 0 || !m.route || m.mode == 4 || !is_input_tag(t.sem_tag[s])) return s;
        int root = t.sem_tag[s]-1;
        int best = position[s]>=-1 ? s : root;
        if (m.route < 3 && position[s]>=-1) return s;
        for (int stage : f.stages) {
            int v = 32+stage;
            if (position[v] < 0 || t.sem_tag[v] != t.sem_tag[s]) continue;
            if (ADDR_COST[t.phys_addr[v]] < ADDR_COST[t.phys_addr[best]]) best = v;
        }
        return best;
    };
    while (static_cast<int>(ordered.size()) < n) {
        bool made_progress = false;
        for (int rank = 0; rank < n; ++rank) {
            int i = permutation[rank];
            if (position[32+i] >= 0) continue;
            auto op = ops[i];
            op.s1_vid = source(op.s1_vid);
            op.s2_vid = source(op.s2_vid);
            if (position[op.s1_vid] == -2 || (op.s2_vid >= 0 && position[op.s2_vid] == -2))
                continue;
            position[32+i] = static_cast<int>(ordered.size());
            ordered.push_back(op);
            made_progress = true;
            break;
        }
        if (!made_progress) return false;
    }
    if (m.mode == 4) {
        // Route one whole suffix of each victim's reader set through a
        // surviving equal-value replica, even if the alternative tier rises.
        // Moving both sets can remove overlapping intervals in scarce tiers.
        for (int stage : {m.first,m.second}) {
            if (stage < 0) continue;
            int victim = 32+stage;
            int tag = t.sem_tag[victim];
            int alias = tag-1;
            if (!is_input_tag(tag)) continue;
            for (int candidate : f.stages) {
                int v = 32+candidate;
                if (v==victim || t.sem_tag[v]!=tag || position[v]>=position[victim])
                    continue;
                if (m.route&1) alias = v;
            }
            std::vector<int> readers;
            for (int read : f.users[victim])
                if (position[read+32] > position[alias]) readers.push_back(position[read+32]);
            std::sort(readers.begin(),readers.end());
            size_t skip = readers.empty() ? 0 : rng.bounded(readers.size());
            if (m.route == 0) skip = 0;
            for (size_t k=skip; k<readers.size(); ++k) {
                auto& op = ordered[readers[k]];
                if (op.s1_vid == victim) op.s1_vid = alias;
                if (op.s2_vid == victim) op.s2_vid = alias;
            }
        }
    }
    bool changed = false;
    for (int i = 0; i < n; ++i) {
        if (ordered[i].old_vid != 32+i || ordered[i].s1_vid != ops[i].s1_vid ||
            ordered[i].s2_vid != ops[i].s2_vid) {
            changed = true;
            break;
        }
    }
        if (!changed || !realize_ssa_with_repair(p.in_addr, ordered, t.out_ssa, 49, rng, out))
        return false;
    if (m.mode == 3) {
        TraceInfo rt;
        if (!build_trace_info(out,rt) || !mut_rotate_add_tree(out,rt,rng,49)) return false;
    }
    return true;
}

