// Joint suffix reorder and physical address allocation from a neutral vertex.
#define main previous_search_main
#include "../../attempt_0075_ub_outer_tempering_incumbent_tempering/work/search_v3.cpp"
#undef main
#include <bit>

struct Tail {
    ConcreteProg root, current, best;
    TraceInfo ti;
    int first, n, best_score, states=0, cap;
    int cell[MAX_VALS], out_index[MAX_VALS];
    unsigned depend[20]{}, remaining_reads[20]{}, reads_mask[MAX_VALS]{};
    int sources[20][2];
    uint64_t fixed_addresses, tier_cells[8]{};
    std::map<std::tuple<unsigned,uint64_t,uint32_t>,int> memo;

    int bound(unsigned todo) const {
        int base=0;
        for(int j=0;j<n;++j) {
            if (!(todo & (1u<<j))) {
                int v=32+first+j;
                base+=std::popcount(reads_mask[v]&todo)*ADDR_COST[cell[v]];
                continue;
            }
            base+=remaining_reads[j];
            for(int v:sources[j])
                if(v>=0 && v<32+first)
                    base+=ADDR_COST[cell[v]];
        }
        return base;
    }

    void visit(unsigned todo, uint64_t key, uint64_t busy, int score, int depth, uint32_t exits) {
        if(score+bound(todo)>=best_score || states>=cap) return;
        auto [it,fresh]=memo.try_emplace(std::tuple{todo,key,exits},score);
        if(!fresh) {
            if(score>=it->second) return;
            it->second=score;
        }
        ++states;
        if(!todo) {
            best=current;
            best_score=score;
            return;
        }
        for(int j=0;j<n;++j) {
            unsigned flag=1u<<j;
            if(!(todo&flag) || (todo&depend[j])) continue;
            int v=32+first+j;
            unsigned after=todo^flag;
            uint64_t freed=busy;
            uint64_t next_key=key;
            int charged=score;
            for(int u:sources[j]) if(u>=0) {
                charged+=ADDR_COST[cell[u]];
                if((reads_mask[u]&after)==0 && out_index[u]<0) {
                    freed &= ~(1ULL<<cell[u]);
                    if(u>=32+first)
                        next_key &= ~(7ULL<<(3*(u-32-first)));
                }
            }
            const bool exit=out_index[v]>=0;
            const int active=(reads_mask[v]&after)!=0;
            for(int t=1;t<=7;++t) {
                uint64_t available=tier_cells[t]&~freed;
                if(!available) continue;
                int a=std::countr_zero(available);
                cell[v]=a;
                if(exit) current.out_addr[out_index[v]]=a;
                current.ops[first+depth]={root.ops[first+j].kind,static_cast<uint8_t>(a),
                    static_cast<uint8_t>(cell[sources[j][0]]),
                    static_cast<uint8_t>(sources[j][1]<0 ? 0 : cell[sources[j][1]])};
                const auto state_key=next_key | (active ? uint64_t(t)<<(3*j) : 0ULL);
                // Exit tier occupancy is determined separately from the live
                // generated values. Address identities inside a tier are free.
                visit(after,state_key,freed | ((active||exit) ? (1ULL<<a) : 0),
                      charged+(exit?t:0),depth+1,exits+(exit ? (1u<<(4*(t-1))) : 0));
            }
        }
    }

    Tail(ConcreteProg p,int length,int max_states):root(p),current(p),first(p.n_ops-length),n(length),cap(max_states) {
        if(!build_trace_info(root,ti)) throw std::runtime_error("invalid root");
        best_score=eval_and_verify_classical(p);
        const int base=32+first;
        std::fill(out_index,out_index+MAX_VALS,-1);
        for(int a=1;a<=49;++a) tier_cells[ADDR_COST[a]]|=1ULL<<a;
        for(int i=0;i<16;++i) out_index[ti.out_ssa[i]]=i;
        int prefix_cost=0;
        for(int i=0;i<first;++i) {
            prefix_cost+=ADDR_COST[p.ops[i].s1];
            if(p.ops[i].kind!=OP_COPY) prefix_cost+=ADDR_COST[p.ops[i].s2];
        }
        for(int v=0;v<base;++v) {
            cell[v]=ti.phys_addr[v];
            if(out_index[v]>=0) prefix_cost+=ADDR_COST[cell[v]];
        }
        for(int j=0;j<n;++j) {
            sources[j][0]=ti.op_s1_ssa[first+j];
            sources[j][1]=ti.op_s2_ssa[first+j];
            for(int v:sources[j]) if(v>=0) {
                reads_mask[v]|=1u<<j;
                if(v>=base) {
                    depend[j]|=1u<<(v-base);
                    ++remaining_reads[v-base];
                }
            }
            if(out_index[base+j]>=0) ++remaining_reads[j];
        }
        const unsigned todo=(1u<<n)-1;
        fixed_addresses=0;
        for(int v=0;v<base;++v)
            if(reads_mask[v] || out_index[v]>=0)
                fixed_addresses|=1ULL<<cell[v];
        visit(todo,0,fixed_addresses,prefix_cost,0,0);
    }
};

int main(int argc,char**argv) {
    if(argc!=5) return 2;
    ConcreteProg p=parse_concrete_ir(read_text_file(argv[1]));
    const int length=std::stoi(argv[2]);
    if(length<1 || length>20) return 3;
    Tail t(p,length,std::stoi(argv[3]));
    std::cout<<argv[1]<<" tail="<<length<<" states="<<t.states<<" cost="<<t.best_score<<" cutoff="<<(t.states>=t.cap)<<std::endl;
    if(t.best_score<665) {
        const auto ir=emit_concrete_ir(t.best);
        if(score_4x4_exact(ir)!=t.best_score) return 4;
        std::ofstream(argv[4])<<ir;
    }
}
