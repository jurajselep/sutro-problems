// Trade adjacent panel edges and rebuild the input routes and reduction trees
// incident to those edges. Leave the unaffected part of the SSA graph intact.
bool mut_adjoint_seam(ConcreteProg& p, const TraceInfo& ti, Rng& rng) {
    std::vector<int> products;
    std::vector<std::pair<int,int>> crossings;
    for (int i = 0; i < p.n_ops; ++i)
        if (p.ops[i].kind == OP_MUL) products.push_back(i);
    for (int a = 0; a + 1 < static_cast<int>(products.size()); ++a) {
        int left = subsum_mask(ti.sem_tag[32 + products[a]]);
        for (int b = a + 1; b < static_cast<int>(products.size()) && b <= a + 4; ++b)
            if (left != subsum_mask(ti.sem_tag[32 + products[b]]))
                crossings.emplace_back(products[a], products[b]);
    }
    if (crossings.empty()) return false;
    auto [a, b] = crossings[rng.bounded(crossings.size())];
    bool cells[16] = {};
    bool owners[32] = {};
    for (int i : {a, b}) {
        cells[subsum_cell(ti.sem_tag[32 + i])] = true;
        owners[ti.sem_tag[ti.op_s1_ssa[i]] - 1] = true;
        owners[ti.sem_tag[ti.op_s2_ssa[i]] - 1] = true;
    }

    std::vector<SsaNode> base;
    std::array<std::vector<int>, 32> owner_positions;
    std::array<std::vector<int>, 16> cell_positions;
    int outputs[16];
    std::copy(ti.out_ssa, ti.out_ssa + 16, outputs);
    for (int slot = 0; slot < p.n_ops; ++slot) {
        int i = slot == a ? b : slot == b ? a : slot;
        auto kind = p.ops[i].kind;
        auto tag = ti.sem_tag[32+i];
        if (kind != OP_MUL && ((is_input_tag(tag) && owners[tag-1])
                || (is_subsum_tag(tag) && cells[subsum_cell(tag)]))) continue;
        if (kind == OP_MUL) {
            const int pos = static_cast<int>(base.size());
            cell_positions[subsum_cell(tag)].push_back(pos);
            for (auto id : {ti.op_s1_ssa[i], ti.op_s2_ssa[i]}) {
                int owner = ti.sem_tag[id] - 1;
                if (owners[owner]) owner_positions[owner].push_back(pos);
            }
        }
        base.push_back({kind,32+i,ti.op_s1_ssa[i],ti.op_s2_ssa[i],p.ops[slot].dst});
    }

    int fresh = p.n_ops + 32;
    // Removed IDs can be reused once every affected reader has been changed.
    std::vector<int> free_ids;
    std::array<bool, MAX_VALS> retained = {};
    for (const auto& node : base) retained[node.old_vid] = true;
    for (int id = 32; id < fresh; ++id)
        if (!retained[id]) free_ids.push_back(id);
    auto allocate = [&]() {
        if (free_ids.empty()) return fresh++;
        int id = free_ids.back();
        free_ids.pop_back();
        return id;
    };
    std::vector<std::vector<SsaNode>> before(base.size()+1), after(base.size()+1);
    for (int owner = 0; owner < 32; ++owner) {
        if (!owners[owner]) continue;
        auto& positions = owner_positions[owner];
        if (positions.size() != 4) return false;
        std::array<int, 4> groups;
        for (int j = 0; j < 4; ++j) {
            auto& node = base[positions[j]];
            int old_slot = node.old_vid - 32;
            int left = ti.op_s1_ssa[old_slot];
            int orig = ti.sem_tag[left] == owner+1 ? left : ti.op_s2_ssa[old_slot];
            groups[j] = orig;
        }
        // Sometimes inherit packet membership. Otherwise create a new suffix
        // capture, or split the use sequence into a pair of short captures.
        if (rng.bounded(3) == 0) {
            int first = rng.bounded(4);
            int tail = rng.bounded(3) ? 4 : rng.range(first+1,4);
            for (int j = 0; j < 4; ++j) groups[j] = j < first || j >= tail ? owner : MAX_VALS;
            if (tail == 4 && first <= 2 && rng.bounded(4) == 0)
                for (int j = first+2; j < 4; ++j) groups[j] = MAX_VALS+1;
        }
        std::array<int, MAX_VALS+2> replicas;
        replicas.fill(-1);
        replicas[owner] = owner;
        int previous = owner;
        for (int j = 0; j < 4; ++j) {
            int group = groups[j];
            int pos = positions[j];
            if (replicas[group] < 0) {
                int copy = allocate();
                auto preferred = group < MAX_VALS ? ti.phys_addr[group] :
                    static_cast<uint8_t>(rng.range(1,4));
                int source = (rng.bounded(4) == 0) ? previous : owner;
                int advance = source == owner && rng.bounded(4)==0 ? rng.range(0,2) : 0;
                before[std::max(0,pos-advance)].push_back({OP_COPY,copy,source,-1,preferred});
                previous = replicas[group] = copy;
            }
            auto& node = base[pos];
            if (ti.sem_tag[ti.op_s1_ssa[node.old_vid - 32]] == owner+1) node.s1_vid = replicas[group];
            else node.s2_vid = replicas[group];
        }
    }

    for (int cell = 0; cell < 16; ++cell) {
        if (!cells[cell]) continue;
        const auto& positions = cell_positions[cell];
        if (positions.size() != 4) return false;
        int times[6], values[6];
        for (int j = 0; j < 4; ++j) {
            times[j] = positions[j];
            values[j] = base[positions[j]].old_vid;
        }
        int tree = rng.bounded(3) ? 3 : rng.bounded(15);
        const auto& spec = TREES_15[tree];
        for (int step = 0; step < 3; ++step) {
            auto [x,y] = spec.steps[step];
            int slot = std::max(times[x],times[y]);
            if (rng.bounded(5) == 0)
                slot = std::min(slot + rng.range(1,3), static_cast<int>(base.size()));
            int result = allocate();
            auto pref = step == 2 ? p.out_addr[cell] : static_cast<uint8_t>(rng.range(1,4));
            after[slot].push_back({OP_ADD,result,values[x],values[y],pref});
            if (step == 2) outputs[cell] = result;
            else {
                times[4+step] = slot;
                values[4+step] = result;
            }
        }
    }
    std::vector<SsaNode> nodes;
    for (int slot = 0; slot <= static_cast<int>(base.size()); ++slot) {
        nodes.insert(nodes.end(), before[slot].begin(), before[slot].end());
        if (slot < static_cast<int>(base.size())) nodes.push_back(base[slot]);
        nodes.insert(nodes.end(), after[slot].begin(), after[slot].end());
    }
    if (fresh > MAX_VALS || nodes.size() > MAX_OPS) return false;
    ConcreteProg candidate{};
    if (!realize_ssa_with_repair(p.in_addr, nodes, outputs, 44, rng, candidate)) return false;
    p = candidate;
    return true;
}
