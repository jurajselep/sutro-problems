#define main scorer_reference_entry
#include "search.cpp"
#undef main

// Keep the 112 arithmetic instructions of the 672 contraction order fixed;
// move only captures of A01, A02, B10 and B20, the four touched input roots.
int main(int argc,char** argv){
    if(argc!=3)return 2;
    ConcreteProg base=parse_concrete_ir(read_text_file(argv[1]));TraceInfo ti{};
    if(!build_trace_info(base,ti) || eval_and_verify_classical(base)!=672)return 3;
    Rng rng{195672};std::vector<int> copies;const int n=base.n_ops;
    auto touched=[](int tag){int x=tag-1;return x==1 || x==2 || x==20 || x==24;};
    for(int i=0;i<n;i++)if(base.ops[i].kind==OP_COPY && touched(ti.sem_tag[i+32]))copies.push_back(i);
    std::map<std::pair<int,uint64_t>,ConcreteProg> best;std::unordered_set<uint64_t> unique;
    int valid=0,proposed=0;std::vector<int> order(n);std::iota(order.begin(),order.end(),0);
    std::vector<int> pos(n);for(int i=0;i<n;i++)pos[i]=2*i;
    auto test=[&](int route){
        ++proposed;std::sort(order.begin(),order.end(),[&](int a,int b){return std::pair<int,int>{pos[a],a}<std::pair<int,int>{pos[b],b};});
        int step[MAX_VALS];std::fill(std::begin(step),std::end(step),-1);
        for(int j=0;j<n;j++)step[32+order[j]]=j;
        std::vector<SsaNode> nodes;
        for(int j=0;j<n;j++){
            int i=order[j];auto op=base.ops[i];
            auto src=[&](int v){if(!is_input_tag(ti.sem_tag[v]) || !touched(ti.sem_tag[v]))return v;
                if(route==0 && step[v]<j)return v;
                int min=1<<29,pick=-1;for(int w=0;w<ti.nV;w++)if(ti.sem_tag[w]==ti.sem_tag[v] && step[w]<j){
                    int tail=std::max(0,j+1-ti.last_read[w]),tier=ADDR_COST[ti.phys_addr[w]];
                    int rating=route==1 ? 8*tail+10*tier : route==2 ? 70*tier+tail : -step[w];
                    if(rating<min){min=rating;pick=w;}
                }return pick;};
            int s=src(ti.op_s1_ssa[i]);int t=op.kind==OP_COPY?-1:src(ti.op_s2_ssa[i]);
            if(s<0 || (t<0 && op.kind!=OP_COPY))std::abort();
            nodes.push_back({op.kind,32+i,s,t,op.dst});
        }
        bool live[MAX_VALS]={};for(int v:ti.out_ssa)live[v]=true;
        for(auto it=nodes.rbegin();it!=nodes.rend();++it)if(live[it->old_vid]){live[it->s1_vid]=true;if(it->kind!=OP_COPY)live[it->s2_vid]=true;}
        std::erase_if(nodes,[&](auto& x){return !live[x.old_vid];});
        uint64_t key=1469598103934665603ULL;for(const auto &x:nodes)key=(key^(uint64_t(x.old_vid)*65536+(x.s1_vid+1)*256+x.s2_vid+1))*1099511628211ULL;
        if(!unique.insert(key).second)return;
        ConcreteProg cand{};if(!realize_ssa_with_repair(base.in_addr,nodes,ti.out_ssa,54,rng,cand))return;
        int score=eval_and_verify_classical(cand);if(score>=INF_COST)return;score=ssa_tier_repack_concrete(cand,score);++valid;
        if(best.size()<18 || score<best.rbegin()->first.first){best[{score,key}]=cand;if(best.size()>18)best.erase(std::prev(best.end()));}
    };
    for(int c:copies){for(int at=0;at<=n;at++)for(int route=0;route<4;route++){pos[c]=2*at-1;test(route);}pos[c]=2*c;}
    if(copies.size()>1)for(int trial=0;trial<22000;trial++){
        for(int c:copies)pos[c]=rng.bounded(3) ? 2*rng.range(0,n)-1 : 2*c;
        test(rng.bounded(4));
    }
    int i=0;for(auto&[key,p]:best){auto out=emit_concrete_ir(p);if(score_4x4_exact(out)!=key.first)return 4;
        std::ofstream(std::string(argv[2])+std::to_string(i)+".ir")<<out;std::cout<<"record "<<i++<<" cost "<<key.first<<"\n";}
    std::cout<<"captures "<<copies.size()<<" requested "<<proposed<<" unique "<<unique.size()<<" valid "<<valid<<"\n";
}
