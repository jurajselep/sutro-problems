#define STAGE_GRAPH_MAIN stage_search_main
#include "stage_graph.cpp"
#undef STAGE_GRAPH_MAIN

#include <bit>
#include <set>

struct Window {
    static constexpr int MAX_WIDTH = 30;
    const ConcreteProg& root;
    const TraceInfo& trace;
    ConcreteProg current, winner, neutral;
    const int first, width, cap;
    const unsigned all;
    int goal, best, visits = 0;
    int source[MAX_WIDTH][2]{}, cell[MAX_VALS]{}, pinned[MAX_VALS]{};
    unsigned depends[MAX_WIDTH]{}, uses[MAX_VALS]{};
    uint64_t reserved = 0, tiers[8]{};
    bool cap_hit = false, tied = false;
    std::string root_key;
    std::unordered_map<std::string,int> memo;

    Window(const ConcreteProg& p, const TraceInfo& t, int lo, int n, int budget)
        : root(p), trace(t), current(p), winner(p), first(lo), width(n), cap(budget), all((1u<<n)-1),
          root_key(arithmetic_key(p,t)) {
        uint64_t busy = 0;
        const int offset = 32+first;
        goal = 0;
        for (int j=0; j<width; ++j) {
            source[j][0] = trace.op_s1_ssa[first+j];
            source[j][1] = trace.op_s2_ssa[first+j];
            for (int s : source[j]) {
                if (s<0) continue;
                uses[s] |= 1u<<j;
                if (s>=offset) depends[j] |= 1u<<(s-offset);
                goal += ADDR_COST[trace.phys_addr[s]];
            }
        }
        for (int v=0; v<offset+width; ++v) {
            if (v>=offset && trace.last_read[v]>first+width) {
                pinned[v]=trace.phys_addr[v];
                reserved |= 1ULL<<pinned[v];
            }
            if (v>=offset) continue;
            cell[v]=trace.phys_addr[v];
            if (trace.last_read[v]>first+width) {
                pinned[v]=cell[v];
                reserved |= 1ULL<<cell[v];
            }
            if (uses[v] || pinned[v]) busy |= 1ULL<<cell[v];
        }
        for (int a=1; a<=49; ++a) tiers[ADDR_COST[a]] |= 1ULL<<a;
        best = goal+1;
        visit(all,busy,0,0);
    }

    // Each unread operand contributes at least its pinned or current
    // tier, otherwise tier one. Binary reads of distinct unknown values
    // cannot both be in tier one.
    int lower(unsigned todo) const {
        int result=0;
        const int offset=32+first;
        for (unsigned ops=todo; ops; ops &= ops-1) {
            const int j=std::countr_zero(ops);
            int min_tier[2]{}, unknown[2]{};
            for (int slot=0; slot<2; ++slot) {
                int s=source[j][slot];
                if (s<0) continue;
                unknown[slot]=s>=offset && (todo & (1u<<(s-offset))) && !pinned[s];
                min_tier[slot]=unknown[slot] ? 1 : ADDR_COST[pinned[s] ? pinned[s] : cell[s]];
            }
            result += min_tier[0]+min_tier[1];
            if (source[j][0]!=source[j][1] && min_tier[0]==1 && min_tier[1]==1 &&
                (unknown[0] || unknown[1])) ++result;
        }
        return result;
    }

    void visit(unsigned todo, uint64_t busy, int cost, int depth) {
        if (visits >= cap) {
            cap_hit=true;
            return;
        }
        // Preserve a neutral witness if present while spending the remaining
        // search budget on strict exits.
        if (cost+lower(todo) >= best || cost+lower(todo)>goal) return;
        if (!todo) {
            if (cost<goal) {
                best=cost;
                winner=current;
            } else if (!tied) {
                TraceInfo check;
                if (build_trace_info(current,check) && arithmetic_key(current,check)!=root_key) {
                    tied=true;
                    neutral=current;
                    best=goal;
                }
            }
            return;
        }

        std::string key(sizeof(todo),0);
        std::memcpy(key.data(),&todo,sizeof(todo));
        for (int k=0; k<width; ++k) {
            const int v=32+first+k;
            key.push_back(char((uses[v]&todo) && !(todo&(1u<<k)) ? cell[v] : 0));
        }
        auto [known,fresh]=memo.try_emplace(std::move(key),cost);
        if (!fresh) {
            if (known->second<=cost) return;
            known->second=cost;
        }
        ++visits;
        for (unsigned ops=todo; ops && visits<cap; ops &= ops-1) {
            const int j=std::countr_zero(ops);
            if (depends[j]&todo) continue;
            const int v=32+first+j;
            const unsigned after=todo^(1u<<j);
            uint64_t next_busy=busy;
            int spent=cost;
            for (int s:source[j]) {
                if (s<0) continue;
                spent+=ADDR_COST[cell[s]];
                if (!pinned[s] && !(uses[s]&after)) next_busy &= ~(1ULL<<cell[s]);
            }
            if (spent>=best) continue;
            uint64_t choices=0;
            const int original=trace.phys_addr[v];
            if (pinned[v]) {
                choices=(1ULL<<pinned[v])&~next_busy;
            } else {
                choices=reserved&~next_busy;
                for (int tier=1; tier<=7; ++tier) {
                    const uint64_t free=tiers[tier]&~(reserved|next_busy);
                    if (free) choices |= free & (~free+1);
                }
            }
            const uint64_t preferred = 1ULL<<original;
            if ((choices & preferred)==0 && !pinned[v] && original<=49 &&
                !(preferred & (reserved|next_busy))) {
                const uint64_t same = choices&tiers[ADDR_COST[original]]&~reserved;
                if (same) choices = (choices^same)|preferred;
            }
            while (choices && visits<cap) {
                const int a = choices & preferred ? original : std::countr_zero(choices);
                choices ^= 1ULL<<a;
                cell[v]=a;
                current.ops[first+depth]={root.ops[first+j].kind, static_cast<uint8_t>(a),
                     static_cast<uint8_t>(cell[source[j][0]]),
                     static_cast<uint8_t>(source[j][1]<0 ? 0 : cell[source[j][1]])};
                const bool active=pinned[v] || (uses[v]&after);
                visit(after,next_busy|(active ? 1ULL<<a : 0),spent,depth+1);
            }
        }
        if (visits>=cap) cap_hit=true;
    }
};

int main(int argc,char** argv) {
    if (argc!=9) return 2;
    const std::string name=argv[1],prefix=argv[2];
    const int first=std::stoi(argv[3]),length=std::stoi(argv[4]),cap=std::stoi(argv[5]);
    const int limit=std::stoi(argv[6]), offset=std::stoi(argv[7]), seed=std::stoi(argv[8]);
    std::ifstream pack(name,std::ios::binary);
    std::ofstream archived(prefix+".irpack",std::ios::binary);
    Rng rng(seed);
    std::set<std::string> emitted;
    int bytes, score, vertex, processed=0, finished=0, open=0, neutral=0;
    char kind;
    uint64_t states=0;
    while(pack>>bytes>>score>>vertex>>kind) {
        pack.get();
        std::string ir(bytes,0);
        if(!pack.read(ir.data(),bytes)) break;
        if (kind!='A' && kind!='W' && (kind!='V' || vertex%97!=offset)) continue;
        if (processed>=limit) break;
        ++processed;
        const auto p=parse_concrete_ir(ir);
        TraceInfo t;
        if (!build_trace_info(p,t)) return 3;
        const auto cuts=stages(p,t);
        std::vector<int> windows;
        for (size_t j=1; j<cuts.size(); ++j) {
            int left = cuts[j-1].copy;
            int right = cuts[j].copy;
            if (right-left>=length-1) continue;
            int lo=first>=0 ? first : std::max(0,std::min(left-1,p.n_ops-length));
            if (lo+length<=p.n_ops && left>=lo && right<lo+length)
                windows.push_back(lo);
        }
        if (windows.empty()) continue;
        int lo=windows[rng.bounded(windows.size())];
        Window w(p,t,lo,length,cap);
        if (w.cap_hit) ++open;
        else ++finished;
        states+=w.visits;
        auto emit = [&](const ConcreteProg& result, int value, char flag) {
            TraceInfo rt;
            if (!build_trace_info(result,rt) || eval_and_verify_classical(result)!=value)
                throw std::runtime_error("invalid window result");
            const auto raw=emit_concrete_ir(result);
            if (score_4x4_exact(raw)!=value) throw std::runtime_error("window score");
            if (flag=='X' || emitted.insert(arithmetic_key(result,rt)).second) {
                archived<<raw.size()<<' '<<value<<' '<<vertex<<' '<<flag<<'\n'<<raw;
                archived.flush();
                return true;
            }
            return false;
        };
        if (w.best<w.goal) {
            int value=score+w.best-w.goal;
            emit(w.winner,value,'X');
            std::ofstream(prefix+".exit.ir")<<emit_concrete_ir(w.winner);
            std::cout<<"exit "<<vertex<<' '<<kind<<' '<<lo<<' '<<length<<' '<<value<<std::endl;
            break;
        }
        if (w.tied && emit(w.neutral,score,'W')) {
            ++neutral;
            std::cout<<"tie "<<vertex<<' '<<kind<<' '<<lo<<' '<<length<<std::endl;
        }
        if (processed%20==0)
            std::cout<<"progress "<<processed<<" capped "<<open<<" exhausted "<<finished
                     <<" states "<<states<<" ties "<<neutral<<std::endl;
    }
    std::cout<<"final "<<processed<<" capped "<<open<<" exhausted "<<finished
             <<" states "<<states<<" ties "<<neutral<<std::endl;
}
