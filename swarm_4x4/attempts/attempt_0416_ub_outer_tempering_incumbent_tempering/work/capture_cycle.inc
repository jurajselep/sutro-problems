// Rotate a reduction and product around a capture, then rebind one direct
// reader to the most recently defined replica of that input direction.
bool mut_capture_cycle(ConcreteProg& p, const TraceInfo& ti, Rng& rng) {
    int captures[MAX_OPS], ncap = 0;
    for (int i = 0; i < p.n_ops; ++i)
        if (p.ops[i].kind == OP_COPY && is_input_tag(ti.sem_tag[32+i]))
            captures[ncap++] = i;
    if (!ncap) return false;
    const int capture = captures[rng.bounded(ncap)];
    int lo = std::max(0, capture-7);
    int hi = std::min(p.n_ops-1, capture+10);
    int math[2] = {-1,-1};
    for (int pick = 0; pick < 2; ++pick) {
        int eligible[MAX_OPS], n = 0;
        const int kind = pick == 0 ? OP_MUL : OP_ADD;
        for (int i = lo; i <= hi; ++i)
            if (p.ops[i].kind == kind) eligible[n++] = i;
        if (!n) return false;
        math[pick] = eligible[rng.bounded(n)];
    }
    std::array<int,3> cuts{capture,math[0],math[1]};
    std::sort(cuts.begin(),cuts.end());
    std::vector<SsaNode> nodes;
    nodes.reserve(p.n_ops);
    for (int i = 0; i < p.n_ops; ++i)
        nodes.push_back({p.ops[i].kind,32+i,ti.op_s1_ssa[i],ti.op_s2_ssa[i],p.ops[i].dst});

    const int direction = ti.sem_tag[32+capture];
    if (rng.bounded(4)) {
        const bool right = rng.bounded(2);
        auto saved = nodes[cuts[0]];
        nodes[cuts[0]] = nodes[cuts[right?2:1]];
        if (right) {
            nodes[cuts[2]] = nodes[cuts[1]];
            nodes[cuts[1]] = saved;
        } else {
            nodes[cuts[1]] = nodes[cuts[2]];
            nodes[cuts[2]] = saved;
        }
    }

    int recent = direction-1;
    std::vector<std::pair<int,int>> alternatives;
    for (int i = 0; i < p.n_ops; ++i) {
        auto& node = nodes[i];
        if (i>=lo && i<=hi) {
            if (node.s1_vid>=0 && ti.sem_tag[node.s1_vid]==direction && node.s1_vid!=recent)
                alternatives.emplace_back(i,recent);
            if (node.s2_vid>=0 && ti.sem_tag[node.s2_vid]==direction && node.s2_vid!=recent)
                alternatives.emplace_back(i,recent);
        }
        if (node.kind == OP_COPY && ti.sem_tag[node.old_vid]==direction)
            recent = node.old_vid;
    }
    if (!alternatives.empty()) {
        auto [i,replica] = alternatives[rng.bounded(alternatives.size())];
        if (ti.sem_tag[nodes[i].s1_vid]==direction) nodes[i].s1_vid = replica;
        else nodes[i].s2_vid = replica;
    }
    ConcreteProg adjusted{};
    if (!realize_ssa_with_repair(p.in_addr, nodes, ti.out_ssa, 44, rng, adjusted))
        return false;
    prune_dead_copies_concrete(adjusted, false);
    p = adjusted;
    return true;
}
