"""Reuse the prior trace scorer with new coupled packet and routing moves."""
from pathlib import Path
base=next(Path('..').glob('attempt_0084*/work/native.cpp')).read_text()
insert=r'''
bool coupled(State& st, const Trace& trace) {
    const int center=st.order[pick(operations)];
    std::vector<int> packet, rest;
    bool routing=pick(100)<33;
    if (routing) {
        if (nodes[center].code!=0) return false;
        std::vector<int*> routes;
        for (int i=trace.birth[center];i<operations;++i) {
            int v=st.order[i];
            if(nodes[v].code==0) continue;
            for (int* src : {&st.left[v],&st.right[v]})
                if (*src>=0 && semantic[*src]==semantic[center])
                    routes.push_back(src);
        }
        if(routes.size()<2) return false;
        int mask=pick(1<<std::min<int>(routes.size(),10));
        bool changed=false;
        for(int i=0;i<int(routes.size()) && i<10;++i) {
            int& source=*routes[i];
            if(mask&(1<<i)) {
                int next=(source==center ? st.left[center] : center);
                changed|=next!=source;
                source=next;
            }
        }
        return changed;
    }
    for(int i=0;i<operations;++i) {
        int v=st.order[i];
        if(v==center || st.left[v]==center || st.right[v]==center)
            packet.push_back(v);
        else rest.push_back(v);
    }
    if(packet.size()<3 || packet.size()>6 || nodes[center].code==0)
        return false;
    const int span=1<<pick(5);
    const int bias = pick(2)*2-1;
    for(int v:packet) {
        int lo=0,hi=rest.size();
        for(int k=0;k<int(rest.size());++k) {
            int w=rest[k];
            if(w==st.left[v] || w==st.right[v]) lo=k+1;
            if(st.left[w]==v || st.right[w]==v) hi=std::min(hi,k);
        }
        if(lo>hi) return false;
        int t=trace.birth[v]-1;
        int target=std::clamp(t + bias*pick(span+1) - int(packet.size())/2,lo,hi);
        rest.insert(rest.begin()+target,v);
    }
    std::copy(rest.begin(),rest.end(),st.order.begin());
    return true;
}
'''
base=base.replace('bool move(State& st,const Trace& trace) {',insert+'''
bool move(State& st,const Trace& trace) {
    if (pick(100)<45) return coupled(st,trace);''')
base=base.replace('double temperature=2.7*std::pow(.085,i/75000.0);',
                  'double temperature=(1.35 + .55*pick(4))*std::pow(.12,i/75000.0);')
Path('work/coupled.cpp').write_text(base)
