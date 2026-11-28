from pathlib import Path
path = Path('work/search_paired.cpp')
s = path.read_text()
s = s.replace('int* order, int mode) {\n    struct Frontier', 'int* order, int mode, int* touched) {\n    struct Frontier')
s = s.replace('    const int product = stage.products', '    touched[0] = ti.sem_tag[32 + stage.copy];\n    const int product = stage.products')
s = s.replace('        const int reach = mode == 13 ? 3 : 7;', '        touched[1] = ti.sem_tag[32 + other.copy];\n        const int reach = mode == 13 || mode == 15 ? 3 : 7;')
s = s.replace('stage.products[stage.count++] = j;', '''if (stage.count < 4) stage.products[stage.count++] = j;''')
marker = '// Move a contiguous chunk and replay'
function = r"""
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
            if (mode == 16 && count > 1) {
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
"""
s = s.replace(marker, function + '\n' + marker)
s = s.replace('''    if (mode >= 11 && rng.bounded(4) != 0) {
        if (!rotate_copy_frontier(p, ti, rng, order, mode)) return false;''', '''    if (mode >= 11 && rng.bounded(4) != 0) {
        int touched[] = {-1, -1};
        if (!rotate_copy_frontier(p, ti, rng, order, mode, touched)) return false;
        if (mode >= 15 && rng.bounded(4) != 0)
            return replay_frontier_ssa(p, ti, rng, order, touched, mode);''')
path.write_text(s)
