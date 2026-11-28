// Rebuild the two input copy trees of one product as a single proposal.
bool mut_dual_graft(ConcreteProg& p, const TraceInfo& ti, Rng& rng) {
    int products[64], count = 0;
    for (int i = 0; i < p.n_ops; ++i)
        if (p.ops[i].kind == OP_MUL) products[count++] = i;
    if (count != 64) return false;
    int pivot = products[rng.bounded(count)];
    std::array<int,2> owners{ti.sem_tag[ti.op_s1_ssa[pivot]]-1,
                             ti.sem_tag[ti.op_s2_ssa[pivot]]-1};
    std::vector<SsaNode> nodes;
    int outputs[16];
    std::copy(ti.out_ssa, ti.out_ssa+16, outputs);
    for (int i = 0; i < p.n_ops; ++i)
        nodes.push_back({p.ops[i].kind,i+32,ti.op_s1_ssa[i],ti.op_s2_ssa[i],p.ops[i].dst});
    std::vector<std::vector<SsaNode>> captures(p.n_ops);
    std::array<bool, MAX_OPS> removed{};
    int fresh = p.n_ops + 32;
    for (int owner : owners) {
        std::array<int*,4> operands{};
        std::array<int,4> readers{};
        int used = 0;
        std::vector<int> copies;
        for (int i = 0; i < p.n_ops; ++i) {
            auto& node = nodes[i];
            if (node.kind == OP_COPY && ti.sem_tag[node.old_vid] == owner+1) {
                removed[i] = true;
                copies.push_back(i);
            }
            if (node.kind != OP_MUL) continue;
            for (auto operand : {&node.s1_vid,&node.s2_vid})
                if (ti.sem_tag[*operand] == owner+1) {
                    if (used == 4) return false;
                    operands[used] = operand;
                    readers[used++] = i;
                }
        }
        if (used != 4) return false;
        int mask_a = rng.range(1,15);
        int mask_b = rng.bounded(3) ? 0 : rng.range(1,15) & ~mask_a;
        bool chained = mask_b && rng.bounded(2);
        if (mask_b && std::countr_zero(static_cast<unsigned>(mask_b)) <
                      std::countr_zero(static_cast<unsigned>(mask_a)))
            std::swap(mask_a,mask_b);
        int n = 0, parent = owner, parent_cut = 0;
        for (int mask : {mask_a,mask_b}) {
            if (!mask) continue;
            const int first = readers[std::countr_zero(static_cast<unsigned>(mask))];
            const int previous = parent == owner ? 0 : parent_cut;
            const int old_pos = copies.size() > static_cast<size_t>(n) ? copies[n] : first;
            int cut = std::clamp(old_pos,previous,first);
            if (rng.bounded(2) == 0)
                cut = std::clamp(first-rng.range(0,4),previous,first);
            const int dest = copies.size() > static_cast<size_t>(n) ? copies[n]+32 : fresh++;
            uint8_t preferred = old_pos < p.n_ops && removed[old_pos] ?
                p.ops[old_pos].dst : static_cast<uint8_t>(rng.range(1,4));
            captures[cut].push_back({OP_COPY,dest,parent,-1,preferred});
            for (int j = 0; j < 4; ++j)
                if (mask >> j & 1) *operands[j] = dest;
            if (chained && n == 0) { parent = dest; parent_cut = cut; }
            ++n;
        }
        for (int j = 0; j < 4; ++j)
            if (!((mask_a | mask_b) >> j & 1)) *operands[j] = owner;
    }
    if (fresh > MAX_VALS) return false;
    std::vector<SsaNode> graft;
    for (int i = 0; i < p.n_ops; ++i) {
        graft.insert(graft.end(),captures[i].begin(),captures[i].end());
        if (!removed[i]) graft.push_back(nodes[i]);
    }
    if (graft.size() > MAX_OPS) return false;
    ConcreteProg realized{};
    if (!realize_ssa_with_repair(p.in_addr,graft,outputs,44,rng,realized)) return false;
    p = realized;
    return true;
}
