#include <queue>
bool joint_move(ConcreteProg& p, const TraceInfo& trace, Rng& rng) {
    int n = p.n_ops;
    int cell = rng.bounded(16), partner = -1, total = 0;
    int overlap[16]{};
    for (int u = 32; u < trace.nV; ++u) {
        auto a = trace.sem_tag[u];
        if (!is_subsum_tag(a) || subsum_cell(a) != cell || subsum_mask(a) == 15) continue;
        for (int v = 32; v < trace.nV; ++v) {
            auto b = trace.sem_tag[v];
            if (!is_subsum_tag(b) || subsum_cell(b) == cell || subsum_mask(b) == 15) continue;
            int len = std::min(trace.last_read[u], trace.last_read[v]) -
                      std::max(trace.birth[u], trace.birth[v]);
            if (len > 0) overlap[subsum_cell(b)] += 1 + (len > 5) +
                (trace.phys_addr[u] <= 9 && trace.phys_addr[v] <= 9);
        }
    }
    for (int c = 0; c < 16; ++c) {
        if (!overlap[c]) continue;
        total += overlap[c];
        if (rng.bounded(total) < static_cast<unsigned>(overlap[c])) partner = c;
    }
    if (partner < 0) return false;
    int cells[]{cell, partner};
    int products[2][4], adds[2][3], nm[2]{}, na[2]{}, priority[MAX_OPS];
    std::vector<SsaNode> nodes(n);
    for (int i = 0; i < n; ++i) {
        nodes[i] = {p.ops[i].kind, i + 32, trace.op_s1_ssa[i], trace.op_s2_ssa[i], p.ops[i].dst};
        priority[i] = 16 * i;
        auto tag = trace.sem_tag[i+32];
        if (!is_subsum_tag(tag)) continue;
        for (int side = 0; side < 2; ++side) {
            if (subsum_cell(tag) != cells[side]) continue;
            if (p.ops[i].kind == OP_MUL && nm[side] < 4) products[side][nm[side]++] = i;
            else if (p.ops[i].kind == OP_ADD && na[side] < 3) adds[side][na[side]++] = i;
            else return false;
        }
    }
    if (nm[0] != 4 || nm[1] != 4 || na[0] != 3 || na[1] != 3) return false;
    int a = rng.bounded(4), b = rng.bounded(4);
    for (int tries = 0; tries < 3 &&
         std::abs(products[0][a]-products[1][b]) > 12; ++tries) {
        a = rng.bounded(4);
        b = rng.bounded(4);
    }
    int x = products[0][a], y = products[1][b];
    if (std::abs(x-y) > 18) return false;
    std::swap(priority[x], priority[y]);
    bool changed_tree = false;
    for (int side = 0; side < 2; ++side) {
        int *prod = products[side], *add = adds[side];
        const auto& tree = TREES_15[rng.bounded(4) ? rng.bounded(4) : rng.bounded(15)];
        for (int j = 0; j < 3; ++j) {
            const auto step = tree.steps[j];
            int u = step.a < 4 ? prod[step.a] : add[step.a-4];
            int v = step.b < 4 ? prod[step.b] : add[step.b-4];
            auto& node = nodes[add[j]];
            changed_tree |= !((node.s1_vid == u+32 && node.s2_vid == v+32) ||
                              (node.s1_vid == v+32 && node.s2_vid == u+32));
            node.s1_vid = u+32;
            node.s2_vid = v+32;
            int ready = std::max(priority[u],priority[v]);
            priority[add[j]] = ready + rng.range(1,5) + (rng.bounded(4) == 0 ? 16*rng.range(1,3) : 0);
        }
    }
    if (rng.bounded(3)) {
        // Place an existing replica before the first moved consumer, or let
        // that product read a different live replica of the same input.
        for (int ix : {x,y}) {
            for (int* ref : {&nodes[ix].s1_vid,&nodes[ix].s2_vid}) {
                int source = *ref;
                if (source < 32 || priority[source-32] <= priority[ix]) continue;
                if (rng.bounded(2)) {
                    priority[source-32] = priority[ix]-1;
                    continue;
                }
                auto tag = trace.sem_tag[source];
                int alternative = -1;
                for (int v = 0; v < trace.nV; ++v) {
                    if (trace.sem_tag[v] != tag || (v >= 32 && priority[v-32] >= priority[ix])) continue;
                    if (alternative < 0 || trace.phys_addr[v] < trace.phys_addr[alternative]) alternative = v;
                }
                if (alternative >= 0) *ref = alternative;
            }
        }
    }
    if (rng.bounded(3) == 0 && n < MAX_OPS) {
        // Split an input interval at the first selected product. Keep a
        // contiguous packet of later reads on the new replica.
        int ix = rng.bounded(2) ? x : y;
        int source = rng.bounded(2) ? nodes[ix].s1_vid : nodes[ix].s2_vid;
        int base = source < 32 ? -16 : priority[source-32];
        int first = priority[ix];
        if (base < first && is_input_tag(trace.sem_tag[source])) {
            int last = first + 16*rng.range(2,24);
            for (int i=0; i<n; ++i) {
                if (priority[i] < first || priority[i] > last || nodes[i].kind != OP_MUL) continue;
                if (nodes[i].s1_vid==source) nodes[i].s1_vid=32+n;
                if (nodes[i].s2_vid==source) nodes[i].s2_vid=32+n;
            }
            priority[n]=first-1;
            nodes.push_back({OP_COPY,32+n,source,-1,static_cast<uint8_t>(rng.range(1,4))});
            ++n;
        }
    }
    if (!changed_tree && rng.bounded(4)) return false;

    // Release dependent instructions only after both operands have been emitted.
    int head[MAX_OPS], links[MAX_OPS*2], child[MAX_OPS*2], count = 0, degree[MAX_OPS]{};
    std::fill(head,head+n,-1);
    using Key = std::pair<int,int>;
    std::priority_queue<Key,std::vector<Key>,std::greater<Key>> ready;
    for (int i = 0; i < n; ++i) {
        for (int src : {nodes[i].s1_vid,nodes[i].s2_vid}) {
            if (src < 32) continue;
            int parent = src-32;
            links[count] = head[parent];
            child[count] = i;
            head[parent] = count++;
            ++degree[i];
        }
        if (!degree[i]) ready.emplace(priority[i],i);
    }
    std::vector<SsaNode> order;
    order.reserve(n);
    while (!ready.empty()) {
        int i = ready.top().second;
        ready.pop();
        order.push_back(nodes[i]);
        for (int edge = head[i]; edge >= 0; edge = links[edge]) {
            int j = child[edge];
            if (!--degree[j]) ready.emplace(priority[j],j);
        }
    }
    ConcreteProg result{};
    if (!realize_ssa_with_repair(p.in_addr, order, trace.out_ssa, 44, rng, result)) return false;
    p = result;
    return true;
}
