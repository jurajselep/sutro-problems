// Frozen classical verifier, SSA extraction, and physical interval recoloring.
#define main reference_annealer_main
#include "search.cpp"
#undef main
#include <numeric>

struct Spill { int producer; int consumer; };
struct Move { int spill; int producer_gap; int consumer_gap; };
struct Search {
    ConcreteProg seed;
    TraceInfo ti{};
    std::vector<Spill> spills;
    std::vector<int> base_order;
    Rng rng{1641203};
    std::unordered_set<uint64_t> schedules;
    std::map<std::pair<int,uint64_t>,ConcreteProg> shortlist;
    std::map<std::pair<int,int>, std::pair<int,ConcreteProg>> strata;
    int best=INF_COST, fewest=INF_COST, low_cost=INF_COST;
    int proposed=0, layouts=0, scored=0;
    std::string prefix, initial;

    Search(const std::string& file, const std::string& prefix):prefix(prefix) {
        initial=read_text_file(file);
        seed=parse_concrete_ir(initial);
        if (!build_trace_info(seed,ti) || score_4x4_exact(initial)!=665) std::abort();
        for (int i=0;i<seed.n_ops;i++) {
            const auto& op=seed.ops[i];
            if (op.kind!=OP_ADD) continue;
            for (int v : {ti.op_s1_ssa[i], ti.op_s2_ssa[i]}) {
                if(v>=32 && ti.phys_addr[v]>25 && seed.ops[v-32].kind==OP_MUL && ti.nreads[v]==1)
                    spills.push_back({v-32,i});
            }
        }
        base_order.resize(seed.n_ops);
        std::iota(base_order.begin(),base_order.end(),0);
        std::cout<<"seed=1641203 spills="<<spills.size()<<" baseline="<<score_4x4_exact(initial)<<"\n";
        for(const auto& x:spills)std::cout<<"  "<<x.producer<<" -> "<<x.consumer<<"\n";
    }

    void probe(const std::vector<Move>& moves,int route) {
        ++proposed;
        const int n=seed.n_ops;
        int priority[MAX_OPS], position[MAX_VALS], last[MAX_VALS];
        bool shifted[MAX_OPS]{};
        for(int i=0;i<n;i++)priority[i]=16*i+14;
        for(auto m:moves) {
            auto x=spills[m.spill];
            priority[x.producer]=16*m.producer_gap+2;
            priority[x.consumer]=16*m.consumer_gap+12;
            shifted[x.producer]=true;
        }
        // When a consumer depends on a partial sum produced immediately before
        // it, advance that small reduction subtree with it. This moves the
        // consumer legally instead of dropping almost every paired proposal.
        auto pull=[&](auto&& self,int node,int depth)->void {
            if(depth==0 || seed.ops[node].kind!=OP_ADD)return;
            for(int v : {ti.op_s1_ssa[node],ti.op_s2_ssa[node]}) {
                if(v<32)continue;
                int parent=v-32;
                if(priority[parent]<priority[node] || seed.ops[parent].kind==OP_COPY)continue;
                priority[parent]=priority[node]-1;
                if(seed.ops[parent].kind==OP_MUL)shifted[parent]=true;
                else self(self,parent,depth-1);
            }
        };
        for(auto m:moves)pull(pull,spills[m.spill].consumer,3);
        auto order=base_order;
        std::stable_sort(order.begin(),order.end(),[&](int a,int b){return priority[a]<priority[b];});
        std::fill(position,position+32,-1);
        std::fill(last,last+ti.nV,-1);
        for(int j=0;j<n;j++)position[32+order[j]]=j;
        for(int j=0;j<n;j++) {
            int i=order[j];
            int s1=ti.op_s1_ssa[i],s2=ti.op_s2_ssa[i];
            // The unchanged uses establish which input routes are already live.
            if(!shifted[i]) {
                last[s1]=std::max(last[s1],j);
                if(s2>=0)last[s2]=std::max(last[s2],j);
            }
        }
        std::vector<SsaNode> nodes;
        uint64_t key=0xcbf29ce484222325ULL;
        bool changed=false;
        for(int j=0;j<n;j++) {
            int i=order[j];
            auto select=[&](int source){
                if(source<0 || !shifted[i] || route==0)return source;
                int candidate=-1, preference=1000000;
                for(int v=0;v<ti.nV;v++) {
                    if(ti.sem_tag[v]!=ti.sem_tag[source] || position[v]>=j)continue;
                    // Vary exact physical price vs extension of the last-use interval.
                    int extension=std::max(0,j-std::max(last[v],position[v]));
                    int price=int(std::ceil(std::sqrt(double(ti.phys_addr[v]))));
                    int metric = route==1 ? 4*extension+price : (route==2 ? extension+16*price : 6*extension+12*price-position[v]/12);
                    if(metric<preference){preference=metric;candidate=v;}
                }
                return candidate;
            };
            int s1=select(ti.op_s1_ssa[i]), s2=select(ti.op_s2_ssa[i]);
            if(s1<0 || position[s1]>=j || (seed.ops[i].kind!=OP_COPY&&(s2<0||position[s2]>=j))) return;
            changed |= i!=j || s1!=ti.op_s1_ssa[i] || s2!=ti.op_s2_ssa[i];
            nodes.push_back({seed.ops[i].kind,32+i,s1,s2,seed.ops[i].dst});
            key=(key^uint64_t((i+1)*65536+(s1+1)*256+s2+1))*0x100000001b3ULL;
        }
        if(!changed || !schedules.insert(key).second)return;
        ConcreteProg result{};
        if(!realize_ssa_with_repair(seed.in_addr,nodes,ti.out_ssa,50,rng,result))return;
        ++layouts;
        auto cost=eval_and_verify_classical(result);
        if(cost>=INF_COST)return;
        cost=ssa_tier_repack_concrete(result,cost);
        if(cost>=INF_COST)return;
        ++scored;
        int life=0;
        for(auto spill:spills)life+=position[32+spill.consumer]-position[32+spill.producer];
        auto stratum=std::make_pair(life/12, rint(double(cost)/4));
        auto ix=std::make_pair(stratum.first,int(stratum.second));
        auto it=strata.find(ix);
        if(it==strata.end()||cost<it->second.first)strata[ix]={cost,result};
        if(shortlist.size()<40 || cost<shortlist.rbegin()->first.first){
            shortlist[{cost,key}]=result;
            if(shortlist.size()>40)shortlist.erase(std::prev(shortlist.end()));
        }
        int r25=0;
        for(int i=0;i<result.n_ops;i++) {
            r25+=result.ops[i].s1>25;
            r25+=result.ops[i].kind!=OP_COPY && result.ops[i].s2>25;
        }
        for(auto addr:result.out_addr)r25+=addr>25;
        if(cost<=best || r25<fewest || (r25==fewest&&cost<low_cost)) {
            const std::string ir=emit_concrete_ir(result);
            if(ir==initial)return;
            if(score_4x4_exact(ir)!=cost)std::abort();
            if(cost<best) {
                best=cost;
                std::ofstream(prefix+"best.ir")<<ir;
                std::cout<<"record cost "<<cost<<" r25 "<<r25<<" route "<<route<<" moves";
                for(auto m:moves)std::cout<<" "<<m.spill<<":"<<m.producer_gap<<":"<<m.consumer_gap;
                std::cout<<"\n"<<std::flush;
            }
            if(r25<fewest || (r25==fewest&&cost<low_cost)) {
                fewest=r25;low_cost=cost;
                std::ofstream(prefix+"low_r25.ir")<<ir;
                std::cout<<"record r25 "<<r25<<" cost "<<cost<<"\n"<<std::flush;
            }
        }
    }
};

int main(int argc,char** argv){
    if(argc!=4 && argc!=5)return 2;
    Search s(argv[1],argv[2]);
    if(s.spills.size()!=9)return 3;
    const auto start=std::chrono::steady_clock::now();
    auto elapsed=[&](){return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
    double budget=std::stod(argv[3]);
    for(int k=0;k<int(s.spills.size());k++) {
        auto x=s.spills[k];int a=x.producer,b=x.consumer;
        for(int i: {a+1,a+2,a+4,(3*a+b)/4,(a+b)/2,(a+3*b)/4,b-4,b-2,b-1,b})
            for(int j: {std::max(i,b-4),b-1,b,i})
                if(i<=j && j<=b)for(int route=0;route<4;route++) s.probe({{k,i,j}},route);
    }
    int rounds=0;
    int round_cap=argc==5?std::stoi(argv[4]):1200000;
    while(elapsed()<budget && rounds<round_cap) {
        ++rounds;const int m=s.rng.range(2,4);
        std::vector<Move> moves;
        std::vector<int> tags(s.spills.size());std::iota(tags.begin(),tags.end(),0);
        auto hub=s.rng.range(10,s.seed.n_ops-2);
        for(int i=0;i<m;i++) {
            int t=s.rng.range(i,int(tags.size())-1);std::swap(tags[i],tags[t]);
            int k=tags[i];auto x=s.spills[k];
            int a=x.producer,b=x.consumer;
            int producer, consumer;
            switch(rounds%3) {
              case 0: producer=std::clamp(hub+s.rng.range(-4,4),a+1,b);consumer=std::max(producer,b-s.rng.range(0,5));break;
              case 1: producer=std::min(b,a+s.rng.range(1,12));consumer=std::max(producer,b-s.rng.range(0,12));break;
              default: producer=s.rng.range(a+1,b);consumer=s.rng.range(producer,b);break;
            }
            moves.push_back({k,producer,consumer});
        }
        s.probe(moves,s.rng.range(0,3));
    }
    for(auto const& [z,v]:s.strata)
        std::ofstream(s.prefix+"life_"+std::to_string(z.first)+"_"+std::to_string(z.second)+".ir")<<emit_concrete_ir(v.second);
    int id=0;
    for(const auto& [rank,candidate]:s.shortlist) {
        std::ofstream(s.prefix+"rank_"+std::to_string(id++)+".ir")<<emit_concrete_ir(candidate);
    }
    std::cout<<"summary attempts "<<s.proposed<<" ordered "<<s.schedules.size()<<" layouts "<<s.layouts<<" scored "<<s.scored<<" best "<<s.best<<" low_r25 "<<s.fewest<<" low_cost "<<s.low_cost<<" seconds "<<elapsed()<<"\n";
}
