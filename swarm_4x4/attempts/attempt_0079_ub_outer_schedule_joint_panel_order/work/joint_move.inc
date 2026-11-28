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
    std::vector<std::pair<int,int>> neighbors;
    for (int x : products[0]) for (int y : products[1]) {
        auto tx=trace.sem_tag[x+32], ty=trace.sem_tag[y+32];
        if (subsum_mask(tx)!=subsum_mask(ty) ||
            subsum_cell(tx)%4==subsum_cell(ty)%4 || std::abs(x-y)>18) continue;
        neighbors.emplace_back(x,y);
    }
    if (neighbors.empty()) return false;
    auto [x,y]=neighbors[rng.bounded(neighbors.size())];
    if (x>y) std::swap(x,y);
    const int cross=priority[y];
    priority[x]=cross+16*rng.range(-1,3)+1;
    priority[y]=cross-16*rng.range(0,6)-1;
    bool changed_tree = false;
    for (int side = 0; side < 2; ++side) {
        int *prod = products[side], *add = adds[side];
        bool replace = rng.bounded(4)==0;
        const auto& tree = TREES_15[rng.bounded(15)];
        for (int j = 0; j < 3; ++j) {
            auto& node = nodes[add[j]];
            if (!replace && add[j] < (side==0?products[0][0]:products[1][0])) continue;
            if (replace) {
                const auto step = tree.steps[j];
                int u = step.a < 4 ? prod[step.a] : add[step.a-4];
                int v = step.b < 4 ? prod[step.b] : add[step.b-4];
                changed_tree |= node.s1_vid != u+32 || node.s2_vid != v+32;
                node.s1_vid = u+32;
                node.s2_vid = v+32;
            }
            if (replace || node.s1_vid==x+32 || node.s2_vid==x+32 ||
                           node.s1_vid==y+32 || node.s2_vid==y+32)
                priority[add[j]] = std::max(priority[node.s1_vid-32],priority[node.s2_vid-32])
                                   + rng.range(1,8);
        }
    }
    bool changed_route = false;
    int last_tag = -1;
    for (int ix:{x,y}) {
        int operand = rng.bounded(2) ? nodes[ix].s1_vid : nodes[ix].s2_vid;
        int tag = trace.sem_tag[operand];
        if (tag == last_tag) continue;
        last_tag=tag;
        int root=tag-1;
        if (root<0 || root>=32) continue;
        std::vector<std::pair<int,int>> uses;
        for (int i=0;i<p.n_ops;++i) {
            auto& node=nodes[i];
            if (node.kind!=OP_MUL) continue;
            if (trace.sem_tag[node.s1_vid]==tag) uses.emplace_back(i,0);
            if (trace.sem_tag[node.s2_vid]==tag) uses.emplace_back(i,1);
        }
        if (uses.size()!=4) continue;
        std::sort(uses.begin(),uses.end(),[&](auto a,auto b){return priority[a.first]<priority[b.first];});
        auto src_at=[&](int j)->int& {
            auto [i,side]=uses[j];
            return side ? nodes[i].s2_vid : nodes[i].s1_vid;
        };
        int fork = -1, source = src_at(0);
        for (int v=32;v<trace.nV;++v) {
            if (v!=source && trace.sem_tag[v]==tag && trace.nreads[v]>0 &&
                nodes[v-32].s1_vid==source) {
                fork=v; break;
            }
        }
        int mask=rng.range(2,14)&14;
        int first=__builtin_ctz(mask);
        if (fork<0) {
            if (n == MAX_OPS || rng.bounded(2)) {
                int old=src_at(first);
                src_at(first)=root;
                changed_route |= old!=root;
                continue;
            }
            fork=32+n++;
            nodes.push_back({OP_COPY,fork,source,-1,static_cast<uint8_t>(rng.range(1,4))});
        }
        priority[fork-32]=priority[uses[first].first]-1-rng.range(0,2)*8;
        for (int j=0;j<4;++j) if(mask&(1<<j)) src_at(j)=fork;
        changed_route=true;
    }
    if (!changed_tree && !changed_route) return false;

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
