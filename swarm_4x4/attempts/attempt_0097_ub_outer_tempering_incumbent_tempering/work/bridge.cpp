#define main previous_search_main
#include "../../attempt_0075_ub_outer_tempering_incumbent_tempering/work/search_v3.cpp"
#undef main

#include <deque>
#include <csignal>
#include <unordered_map>

static volatile std::sig_atomic_t stop_requested=0;
void request_stop(int) { stop_requested=1; }

struct Vertex {
    ConcreteProg p;
    unsigned parent;
    unsigned depth;
    unsigned expanded = 0;
};

std::string arithmetic_order(const ConcreteProg& p, const TraceInfo& t) {
    std::string key;
    key.reserve(224);
    for (int i = 0; i < p.n_ops; ++i) {
        if (p.ops[i].kind == OP_COPY) continue;
        unsigned tag = t.sem_tag[32+i];
        key.push_back(tag & 255);
        key.push_back(tag >> 8);
    }
    return key;
}

bool relocate(const ConcreteProg& p, const TraceInfo& t, const int* order, Rng& rng, ConcreteProg& dest) {
    int pos[MAX_VALS];
    std::fill(pos,pos+32,-1);
    for (int i=0;i<p.n_ops;++i) pos[32+order[i]]=i;
    std::vector<SsaNode> nodes;
    nodes.reserve(p.n_ops);
    for (int i=0;i<p.n_ops;++i) {
        int j=order[i], a=t.op_s1_ssa[j], b=t.op_s2_ssa[j];
        if (pos[a]>=i || (b>=0 && pos[b]>=i)) return false;
        nodes.push_back({p.ops[j].kind,32+j,a,b,p.ops[j].dst});
    }
    return realize_ssa_with_repair(p.in_addr,nodes,t.out_ssa,49,rng,dest);
}

int main(int argc, char** argv) {
    if (argc < 6) return 2;
    std::signal(SIGTERM,request_stop);
    const auto start = std::chrono::steady_clock::now();
    auto elapsed = [&] {return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
    const double seconds = std::stod(argv[1]);
    const std::string prefix = argv[2];
    Rng rng(std::stoull(argv[3]));
    const int variant=std::stoi(argv[4]);
    const auto root = parse_concrete_ir(read_text_file(argv[5]));
    int target=eval_and_verify_classical(root);
    std::deque<Vertex> vertices;
    std::unordered_map<std::string,unsigned> ids;
    std::unordered_set<std::string> sampled;
    std::unordered_set<std::string> stage_patterns;
    std::vector<unsigned> stage_frontier;
    std::ofstream orders(prefix+".orders", std::ios::binary);
    const unsigned vertex_cap= variant==0 ? 40000 : variant==1 ? 110000 : 420000;
    std::ofstream edges(prefix+".edges"), pool(prefix+".pool");
    uint64_t legal=0, attempts=0, ties=0, exits=0, rejected_depth_one=0;
    unsigned out_count=0, max_depth=0; int root_min=INF_COST;
    auto ensure = [&](ConcreteProg p, unsigned parent, unsigned depth) {
        TraceInfo t;
        if (!build_trace_info(p,t)) throw std::runtime_error("trace");
        auto sig=arithmetic_order(p,t);
        auto [it,novel]=ids.try_emplace(sig,vertices.size());
        if (novel) {
            vertices.push_back({p,parent,depth});
            orders.write(sig.data(),sig.size());
            if (variant>=2) {
                std::string pattern;
                for (int i=0;i<p.n_ops;++i) {
                    if (p.ops[i].kind==OP_ADD) continue;
                    if (p.ops[i].kind==OP_COPY && ADDR_COST[p.ops[i].dst]>2) continue;
                    const unsigned tag=t.sem_tag[32+i];
                    pattern.push_back(tag & 255);
                    pattern.push_back(tag >> 8);
                }
                if (stage_patterns.insert(std::move(pattern)).second) stage_frontier.push_back(it->second);
            }
            max_depth=std::max(max_depth,depth);
        }
        return std::pair(it->second,novel);
    };
    auto emit = [&](ConcreteProg const& p, int cost, std::string const& name) {
        const auto ir=emit_concrete_ir(p);
        if (score_4x4_exact(ir)!=cost) throw std::runtime_error("score mismatch");
        std::ofstream(name) << ir;
    };
    ensure(root,0,0);
    auto visit = [&](ConcreteProg &p, unsigned id, int kind, bool initial, bool allow_repack) {
        ++attempts;
        int cost=eval_and_verify_classical(p);
        if (cost>=INF_COST) return;
        ++legal;
        if (allow_repack && cost>target && cost<=target+((initial || variant==2) ? 14 : 6)) {
            cost=ssa_tier_repack_concrete(p,cost);
        }
        if (initial) root_min=std::min(root_min,cost);
        if (cost<=target) {
            TraceInfo t;
            if (!build_trace_info(p,t)) throw std::runtime_error("trace");
            auto sig=arithmetic_order(p,t);
            if (cost<target) {
                ++exits;
                const auto name=prefix+".exit"+std::to_string(exits)+".ir";
                emit(p,cost,name);
                auto previous=ids.find(sig);
                edges << "exit " << id << ' ' << kind << ' ' << cost << ' ' << name
                      << ' ' << (previous==ids.end() ? -1 : int(previous->second)) << std::endl;
                std::cout << "exit cost=" << cost << " parent=" << id
                          << " depth=" << vertices[id].depth << " time=" << elapsed() << std::endl;
                for(unsigned v=id; v; v=vertices[v].parent) {
                    emit(vertices[v].p,target,prefix+".path"+std::to_string(v)+".ir");
                }
                return;
            }
            ++ties;
            if (initial) ++rejected_depth_one;
            unsigned node;
            bool fresh=false;
            const auto known=ids.find(sig);
            if (known!=ids.end()) node=known->second;
            else if (vertices.size()<vertex_cap)
                std::tie(node,fresh)=ensure(p,id,vertices[id].depth+1);
            else return;
            if (node!=id && (fresh || (ties%313==0)))
                edges << id << ' ' << node << ' ' << kind << ' ' << int(fresh) << '\n';
            if (!fresh || (!initial && rng.bounded(16)!=0)) return;
        } else {
            if (cost>target+5 || (!initial && rng.bounded(75)!=0)) return;
        }
        TraceInfo t;
        if (!build_trace_info(p,t)) throw std::runtime_error("trace");
        auto key=arithmetic_order(p,t);
        // Sample one fixed copy/route trace for each arithmetic order in the disk pool.
        const unsigned pool_limit = variant>=2 ? (initial ? 600u : 600u+unsigned(2600*elapsed()/seconds)) : 9500u;
        if (out_count>=pool_limit || !sampled.insert(key).second) return;
        auto name=prefix+".s"+std::to_string(++out_count)+".ir";
        emit(p,cost,name);
        pool << name << ' ' << cost << ' ' << id << ' ' << kind << std::endl;
    };
    const int M=root.n_ops;
    TraceInfo t;
    if (!build_trace_info(root,t)) return 3;
    int order[MAX_OPS];
    std::iota(order,order+M,0);
    // Exhaust every pair of indices for a single SSA instruction relocation.
    for(int i=0;i<M;++i) for(int j=0;j<M;++j) {
        if(i==j) continue;
        std::iota(order,order+M,0);
        if (j<i) std::rotate(order+j,order+i,order+i+1);
        else std::rotate(order+i,order+i+1,order+j+1);
        ConcreteProg p{};
        if(relocate(root,t,order,rng,p)) visit(p,0,0,true,true);
    }
    std::cout << "root singles legal=" << legal << " min=" << root_min
              << " tied_moves=" << rejected_depth_one << " vertices=" << vertices.size() << std::endl;

    auto sweep = [&](unsigned id, int reach, bool initial) {
        auto const& base=vertices[id].p;
        TraceInfo ti;
        if (!build_trace_info(base,ti)) throw std::runtime_error("trace");
        int m=base.n_ops;
        // One exchange of adjacent blocks. Each block may include staging,
        // products and their reductions. Test dependencies on the final order.
        for(int mid=1;mid<m;++mid) {
            for(int a=1;a<=reach && a<=mid;++a) {
                for(int b=1;b<=reach && mid+b<=m;++b) {
                    if(!initial && variant>0 && a+b>5 && rng.bounded(3)!=0) continue;
                    std::iota(order,order+m,0);
                    std::rotate(order+mid-a,order+mid,order+mid+b);
                    ConcreteProg p{};
                    if(relocate(base,ti,order,rng,p)) visit(p,id,1,initial,true);
                }
            }
        }
    };
    sweep(0,variant==0 ? 3 : 12,true);
    std::cout << "root compounds min=" << root_min << " vertices=" << vertices.size()
              << " legal=" << legal << std::endl;
    edges.flush();
    for(unsigned epoch=0;elapsed()<seconds && exits==0 && !stop_requested;++epoch) {
        unsigned id;
        if(variant==0 && epoch+1<vertices.size()) id=epoch+1;
        else if (variant>=2 && epoch%5!=0) {
            unsigned range=stage_frontier.size();
            unsigned base=epoch%2 ? range/2 : 0;
            id=stage_frontier[base+rng.bounded(range-base)];
        }
        else if (epoch+1<vertices.size() && epoch%3==0) id=epoch+1;
        else id=rng.bounded(vertices.size());
        const auto& base=vertices[id].p;
        TraceInfo ti;
        if (!build_trace_info(base,ti)) return 4;
        if(vertices[id].expanded++==0 && (variant==0 || epoch<130 || epoch%9==0)) {
            sweep(id,variant==0 ? 3 : 5,false);
        }
        if (variant==4) {
            int cuts[MAX_OPS], count=0;
            for(int k=4;k+4<base.n_ops;++k)
                if(base.ops[k].kind==OP_COPY && ADDR_COST[base.ops[k].dst]<=2)
                    cuts[count++]=k;
            for(int n=0;n<2 && count;++n) {
                const int cut=cuts[rng.bounded(count)];
                const int width=5+rng.bounded(3);
                const int first=std::clamp(cut-int(rng.bounded(width)),0,base.n_ops-width);
                const int last=first+width;
                std::iota(order,order+base.n_ops,0);
                while(std::next_permutation(order+first,order+last)) {
                    ConcreteProg p{};
                    if(relocate(base,ti,order,rng,p)) visit(p,id,5,false,true);
                }
            }
        }
        if (variant==2 || variant==3) {
            // Couple two block exchanges across a cut near a cheap staging
            // copy, using the final SSA order to test both changes together.
            int cuts[MAX_OPS], count=0;
            for(int k=1;k+1<base.n_ops;++k)
                if (base.ops[k].kind==OP_COPY && ADDR_COST[base.ops[k].dst]<=2)
                    cuts[count++]=k;
            for(int n=0;n<90 && count;++n) {
                int cut=cuts[rng.bounded(count)];
                if (variant==3 && n%5!=0 && cut<base.n_ops-47) continue;
                std::iota(order,order+base.n_ops,0);
                for (int j=0;j<2;++j) {
                    int mid=std::clamp(cut+rng.range(-7,8),1,base.n_ops-1);
                    int left=mid-rng.range(1,std::min(mid,6));
                    int right=mid+rng.range(1,std::min(base.n_ops-mid,6));
                    std::rotate(order+left,order+mid,order+right);
                }
                ConcreteProg p=base;
                const int tag0=ti.sem_tag[32+cut];
                if (n%2==0 ? relocate(base,ti,order,rng,p) :
                    replay_frontier_ssa(p,ti,rng,order,std::array{tag0,0}.data(),16))
                    visit(p,id,4,false,n%5==0);
            }
        }
        for(int n=0;n<(variant==0 ? 50 : 140);++n) {
            auto p=base;
            bool coupled=false;
            const int profile=10+rng.bounded(7);
            if(propose(p,ti,rng,profile,coupled)) {
                // A compound can temporarily pass through a more expensive legal
                // schedule before its final, non-increasing graph edge is priced.
                if (variant>0 && n%3==0 && eval_and_verify_classical(p)<=target+10) {
                    TraceInfo intermediate;
                    auto q=p;
                    bool second=false;
                    if(build_trace_info(p,intermediate) && propose(q,intermediate,rng,profile,second))
                        p=q;
                }
                visit(p,id,coupled ? 2 : 3,false,n%4==0);
            }
        }
        if(epoch%100==0) {
            edges.flush();
            std::cout << "t=" << elapsed() << " expanded=" << epoch+1 << " vertices=" << vertices.size()
                      << " depth=" << max_depth << " legal=" << legal << " ties=" << ties
                      << " emitted=" << out_count << " stage_patterns=" << stage_patterns.size() << std::endl;
        }
    }
    std::cout << "done seconds=" << elapsed() << " vertices=" << vertices.size() << " max_depth=" << max_depth
              << " legal=" << legal << " attempts=" << attempts << " ties=" << ties << " exits=" << exits << " emitted=" << out_count << " stage_patterns=" << stage_patterns.size() << std::endl;
}
