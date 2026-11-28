// Canonicalize each input's copy tree by the semantic product leaves.
std::pair<std::string,std::string> adjoint_signatures(const ConcreteProg& p, const TraceInfo& ti) {
    std::array<std::vector<std::string>, MAX_VALS> children;
    std::string math;
    for (int i = 0; i < p.n_ops; ++i)
        if (p.ops[i].kind != OP_COPY) math.push_back('0' + p.ops[i].kind);
    for (int i = p.n_ops - 1; i >= 0; --i) {
        if (p.ops[i].kind == OP_COPY && is_input_tag(ti.sem_tag[i + 32])) {
            auto &group = children[i + 32];
            std::sort(group.begin(), group.end());
            std::string expression = "(";
            for (auto &child : group) expression += child;
            children[ti.op_s1_ssa[i]].push_back(expression + ")");
        } else if (p.ops[i].kind == OP_MUL) {
            auto label = std::to_string(ti.sem_tag[i + 32]) + ",";
            children[ti.op_s1_ssa[i]].push_back(label);
            children[ti.op_s2_ssa[i]].push_back(label);
        }
    }
    std::string tree;
    for (int i = 0; i < 32; ++i) {
        auto &group = children[i];
        std::sort(group.begin(), group.end());
        for (auto &child : group) tree += child;
        tree += ';';
    }
    return {math,tree};
}
