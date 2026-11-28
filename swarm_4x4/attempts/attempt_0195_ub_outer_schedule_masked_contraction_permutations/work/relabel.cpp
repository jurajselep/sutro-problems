// Simultaneous contraction-index permutations in selected sets of output cells.
#define main previous_search_entry
#include "search.cpp"
#undef main

using Perm = std::array<int,4>;
struct Record { int mask, perm, route, moved, removed; ConcreteProg prog; };
struct Probe {
    ConcreteProg base;
    TraceInfo trace{};
    std::array<std::vector<int>,32> replicas;
    std::vector<Perm> maps;
    Rng rng;
    std::map<std::pair<int,uint64_t>,Record> archive;
    std::unordered_set<uint64_t> keys;
    int requested=0, repaired=0, valid=0;
    std::map<int,int> hist;
    Probe(const std::string& path,int random_seed):rng(random_seed) {
        base=parse_concrete_ir(read_text_file(path));
        if(!build_trace_info(base,trace) || eval_and_verify_classical(base)!=665) std::abort();
        for(int v=0;v<trace.nV;v++) if(is_input_tag(trace.sem_tag[v])) replicas[trace.sem_tag[v]-1].push_back(v);
        Perm p={0,1,2,3}; do { maps.push_back(p); } while(std::next_permutation(p.begin(),p.end()));
    }
    int choose(int old,int root,int at,int route) const {
        if(trace.sem_tag[old]==root+1)return old;
        int chosen=-1,minimum=1<<29;
        for(int v:replicas[root]){
            if(trace.birth[v]>=at) continue;
            const int over=std::max(0,at-trace.last_read[v]);
            const int tier=ADDR_COST[trace.phys_addr[v]];
            const int pref=route==0 ? 12*over+2*tier : route==1 ? 5*over+20*tier : route==2 ? -trace.birth[v] : 150*tier+over;
            if(pref<minimum){chosen=v;minimum=pref;}
        }
        if(chosen<0) std::abort();
        return chosen;
    }
    void test(int mask,int perm,int route){
        if(mask==0 || mask==65535 || perm==0)return;
        ++requested;
        std::vector<SsaNode> nodes;nodes.reserve(base.n_ops);
        int moved=0;
        for(int i=0;i<base.n_ops;i++){
            const auto &op=base.ops[i];
            int s1=trace.op_s1_ssa[i],s2=trace.op_s2_ssa[i];
            if(op.kind==OP_MUL){
                int left=trace.sem_tag[s1]-1,right=trace.sem_tag[s2]-1;
                bool swapped=left>=16;
                int aa=swapped?right:left,bb=swapped?left:right;
                int r=aa/4,k=aa%4,c=(bb-16)%4;
                int nk=(mask & (1<<(4*r+c))) ? maps[perm][k] : k;
                if(nk!=k){
                    int newa=4*r+nk,newb=16+4*nk+c;
                    s1=choose(s1,swapped?newb:newa,i+1,route);
                    s2=choose(s2,swapped?newa:newb,i+1,route);++moved;
                }
            }
            nodes.push_back({op.kind,32+i,s1,s2,op.dst});
        }
        bool live[MAX_VALS]={};for(int v:trace.out_ssa)live[v]=true;
        for(auto it=nodes.rbegin();it!=nodes.rend();++it){
            if(!live[it->old_vid])continue;
            live[it->s1_vid]=true;if(it->kind!=OP_COPY)live[it->s2_vid]=true;
        }
        auto end=std::remove_if(nodes.begin(),nodes.end(),[&](auto &n){return !live[n.old_vid];});
        int removed=std::distance(end,nodes.end());nodes.erase(end,nodes.end());
        uint64_t key=1469598103934665603ULL;
        for(const auto& n:nodes){key=(key^(uint64_t(n.old_vid)*65536+(n.s1_vid+1)*256+(n.s2_vid+1)))*1099511628211ULL;}
        if(!keys.insert(key).second)return;
        ConcreteProg result{};
        if(!realize_ssa_with_repair(base.in_addr,nodes,trace.out_ssa,54,rng,result))return;
        ++repaired;int cost=eval_and_verify_classical(result);
        if(cost>=INF_COST)return;
        cost=ssa_tier_repack_concrete(result,cost);
        if(cost>=INF_COST)return;
        ++valid;++hist[cost];
        if(archive.size()<24 || cost<archive.rbegin()->first.first){
            archive[{cost,key}]={mask,perm,route,moved,removed,result};
            if(archive.size()>24)archive.erase(std::prev(archive.end()));
        }
    }
};

int main(int argc,char** argv){
    if(argc!=6)return 2;
    Probe p(argv[1],std::stoi(argv[4]));
    const auto begin=std::chrono::steady_clock::now();const int seconds=std::stoi(argv[3]);
    auto within=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-begin).count()<seconds;};
    std::vector<int> masks;
    for(int s=1;s<65535;s++){
        int n=std::popcount(unsigned(s));
        if(n<=2 || ((s&0xF)*0x1111==s) || (s==0x000F || s==0x00F0 || s==0x0F00 || s==0xF000))masks.push_back(s);
    }
    for(int rs=1;rs<16;rs++)for(int cs=1;cs<16;cs++){
        int s=0;for(int r=0;r<4;r++)if((rs>>r)&1)s|=cs<<(4*r);
        if(s!=65535)masks.push_back(s);
    }
    std::sort(masks.begin(),masks.end());masks.erase(std::unique(masks.begin(),masks.end()),masks.end());
    for(int s:masks)for(int v=1;v<24;v++)if(within()){
        int dist=0;for(int k=0;k<4;k++)dist+=p.maps[v][k]!=k;
        if(dist==2)for(int route=0;route<4;route++)p.test(s,v,route);
    }
    int rounds=0,max_rounds=std::stoi(argv[5]);
    while(within() && rounds++<max_rounds){
        int mask=p.rng.range(1,65534),perm=p.rng.range(1,23);
        if(!p.archive.empty() && p.rng.bounded(4)!=0){
            auto it=p.archive.begin();std::advance(it,p.rng.bounded(p.archive.size()));
            const auto& rec=it->second;mask=rec.mask^(1<<p.rng.bounded(16));
            if(p.rng.bounded(3)==0)mask^=masks[p.rng.bounded(masks.size())];
            if(p.rng.bounded(3)!=0)perm=rec.perm;
        }
        p.test(mask,perm,p.rng.bounded(4));
    }
    int rank=0;for(const auto& [key,rec]:p.archive){
        const std::string ir=emit_concrete_ir(rec.prog);if(score_4x4_exact(ir)!=key.first)return 5;
        std::ofstream(std::string(argv[2])+std::to_string(rank)+".ir")<<ir;
        std::cout<<"record "<<rank++<<" cost "<<key.first<<" mask "<<rec.mask<<" perm "<<rec.perm<<" route "<<rec.route<<" changed_products "<<rec.moved<<" removed_copies "<<rec.removed<<"\n";
    }
    std::cout<<"requested "<<p.requested<<" unique "<<p.keys.size()<<" colored "<<p.repaired<<" valid "<<p.valid<<" sampled_rounds "<<rounds<<"\n";
    return p.valid==0?6:0;
}
