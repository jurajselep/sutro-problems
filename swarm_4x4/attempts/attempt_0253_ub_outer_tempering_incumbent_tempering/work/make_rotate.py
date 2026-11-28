"""Add dependent reassociation to the coupled live-context scheduler."""
from pathlib import Path
base=Path('work/coupled.cpp').read_text()
insert=r'''
std::array<bool,capacity> linear_form, quadratic, tile_effect;

void mark_tile(const State& st) {
    for(int v=32;v<count;++v) {
        int l=st.left[v],r=st.right[v],code=nodes[v].code;
        quadratic[v]=(code==3 || quadratic[l] || (r>=0 && quadratic[r]));
        linear_form[v]=(code==1 || code==2) && !quadratic[v];
        tile_effect[v]=tile_effect[l] || (r>=0 && tile_effect[r]) || linear_form[v];
    }
}

bool rotate_reduction(State& st, const Trace& trace) {
    int outer=st.order[pick(operations)];
    if((nodes[outer].code!=1 && nodes[outer].code!=2) || !quadratic[outer] || !tile_effect[outer])
        return false;
    int& branch=pick(2)?st.left[outer]:st.right[outer];
    int& peer=(&branch==&st.left[outer])?st.right[outer]:st.left[outer];
    if(branch<32 || (nodes[branch].code!=1 && nodes[branch].code!=2) || trace.reads[branch]!=1)
        return false;
    int inner=branch;
    int& leaf=pick(2)?st.left[inner]:st.right[inner];
    int branch_sign = (&branch==&st.right[outer] && nodes[outer].code==2)?-1:1;
    int peer_sign = (&peer==&st.right[outer] && nodes[outer].code==2)?-1:1;
    int leaf_sign=branch_sign*((&leaf==&st.right[inner] && nodes[inner].code==2)?-1:1);
    if(leaf==peer || leaf_sign!=peer_sign) return false;
    std::swap(leaf,peer);
    int position=-1, latest=-1, user=-1;
    for(int k=0;k<operations;++k) {
        int v=st.order[k];
        if(v==inner) position=k;
        if(v==outer) user=k;
        if(v==st.left[inner] || v==st.right[inner]) latest=k;
    }
    if(latest>position) {
        int at=latest + pick(user-latest);
        std::rotate(st.order.begin()+position,st.order.begin()+position+1,st.order.begin()+at+1);
    }
    return true;
}
'''
base=base.replace('bool move(State& st,const Trace& trace) {',insert+'''
bool move(State& st,const Trace& trace) {
    if(pick(100)<22) return rotate_reduction(st,trace);''')
base=base.replace('    Trace tr{};', '    mark_tile(seed);\n    Trace tr{};')
Path('work/rotate.cpp').write_text(base)
