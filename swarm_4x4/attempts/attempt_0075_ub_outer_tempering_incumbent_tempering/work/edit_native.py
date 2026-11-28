from pathlib import Path
path = Path("work/search_paired.cpp")
src = path.read_text()
insert = r"""
// Rotate a short frontier around a copy and one or two of its product readers.
// A reader may migrate to a different overlapping replica during semantic replay.
bool rotate_copy_frontier(const ConcreteProg& p, const TraceInfo& ti, Rng& rng, int* order, int mode) {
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
                stage.products[stage.count++] = j;
        }
        if (stage.count > 0) eligible[count++] = k;
    }
    if (!count) return false;
    const auto& stage = stages[eligible[rng.bounded(count)]];
    const int product = stage.products[rng.bounded(stage.count)];
    const int sign = rng.bounded(2) ? 1 : -1;
    const auto slide = [&](int old, int target) {
        int pos = static_cast<int>(std::find(order, order + p.n_ops, old) - order);
        target = std::clamp(target, 0, p.n_ops - 1);
        if (target < pos) std::rotate(order + target, order + pos, order + pos + 1);
        if (target > pos) std::rotate(order + pos, order + pos + 1, order + target + 1);
    };
    slide(product, product + sign * rng.range(1, mode == 11 ? 4 : 8));
    if (mode == 12 && stage.count > 1) {
        const int other = stage.products[rng.bounded(stage.count)];
        if (other != product) slide(other, other + sign * rng.range(1, 5));
    }
    slide(stage.copy, stage.copy + sign * rng.range(1, mode == 11 ? 4 : 8));
    return order[stage.copy] != stage.copy && order[product] != product;
}
"""
where = "// Move a contiguous chunk and replay"
src = src.replace(where, insert + "\n" + where)
src = src.replace("if (mode >= 9 && rng.bounded(3) != 0) {", """if (mode >= 11 && rng.bounded(4) != 0) {
        if (!rotate_copy_frontier(p, ti, rng, order, mode)) return false;
    } else if (mode >= 9 && mode <= 10 && rng.bounded(3) != 0) {""")
# Alternate between preserving original operands and repricing overlapping aliases.
src = src.replace("(local || ADDR_COST[a] == ADDR_COST[cheapest])", "(preserve_route || ADDR_COST[a] == ADDR_COST[cheapest])")
src = src.replace("int pending[MAX_TAGS]{};", "const bool preserve_route = local && (mode < 11 || rng.bounded(2) == 0);\n    int pending[MAX_TAGS]{};")
path.write_text(src)
