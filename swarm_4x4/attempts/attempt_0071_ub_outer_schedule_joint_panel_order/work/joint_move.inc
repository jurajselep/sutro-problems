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
    int x = products[0][3], y = products[1][3];
    if (rng.bounded(4)==0) x = products[0][rng.bounded(4)];
    if (rng.bounded(4)==0) y = products[1][rng.bounded(4)];
    if (std::abs(x-y)>24) return false;
    if (rng.bounded(5)==0) std::swap(priority[x],priority[y]);
    else {
        priority[x] += 16*rng.range(-3,3)+1;
        priority[y] += 16*rng.range(-3,3)-1;
    }
    for (int side=0;side<2;++side) {
        auto *a=adds[side];
        int peak = side?y:x;
        if (rng.bounded(3)==0) {
            int j=rng.range(1,2), leaf=a[j];
            auto& outer=nodes[leaf];
            int inner=outer.s1_vid-32, sibling=outer.s2_vid;
            if (inner != a[0] && inner != a[1]) {
                inner=outer.s2_vid-32;
                sibling=outer.s1_vid;
            }
            if ((inner==a[0]||inner==a[1])&&inner<leaf) {
                auto& sum=nodes[inner];
                int& v=rng.bounded(2)?sum.s1_vid:sum.s2_vid;
                int moved=v; v=sibling;
                if (outer.s1_vid==inner+32) outer.s2_vid=moved;
                else outer.s1_vid=moved;
            }
        }
        for(int j=0;j<3;++j){
            int k=a[j];
            if(k<peak-1 || k>peak+5)continue;
            int u=nodes[k].s1_vid-32,v=nodes[k].s2_vid-32;
            if(u<0||v<0)continue;
            priority[k]=std::max(priority[u],priority[v])+1+rng.bounded(2)*16;
        }
    }
    // Shift an input replica's retained use packet, including its first copy.
    for(int j:{x,y}){
        int& src=rng.bounded(2)?nodes[j].s1_vid:nodes[j].s2_vid;
        if(src<32)continue;
        auto& cp=nodes[src-32];
        if(cp.kind!=OP_COPY)continue;
        if(rng.bounded(4)==0){
            int parent=cp.s1_vid;
            if(parent<32 || priority[parent-32]<priority[j])src=parent;
        }else if(rng.bounded(2)==0){
            priority[src-32]=std::min(priority[src-32]+16*rng.range(-2,2),priority[j]-1);
        }else{
            int tag=trace.sem_tag[src];
            for(int v=src-1;v>=32;--v) {
                if(trace.sem_tag[v]!=tag || priority[v-32]>=priority[j])continue;
                if(rng.bounded(2)==0) src=v;
                break;
            }
        }
    }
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
