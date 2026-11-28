#define PLATEAU_HELPERS_ONLY
#include "plateau.cpp"

struct Recipe {
    uint64_t seed;
    int first, second, third;
    bool repack;
};

bool atom(ConcreteProg& p, const TraceInfo& t, Rng& rng, int kind) {
    switch (kind) {
        case 0: return mut_topo_shift(p,t,rng,44);
        case 1: return mut_semantic_block(p,t,rng);
        case 2: return mut_rotate_add_tree(p,t,rng,44);
        case 3: return mut_contraction_swap(p,t,rng,44);
        case 4: return mut_restage(p,t,rng);
        case 5: return mut_insert_copy(p,t,rng,44);
        case 6: return mut_delete_copy(p,t,rng,44);
        case 7: return mut_kempe_ssa(p,t,rng,44);
        case 8: return mut_recolor_def(p,t,rng,44);
        case 9: return reroute_to_cheapest_replicas(p), true;
    }
    return false;
}

int execute(const ConcreteProg& parent, const TraceInfo& trace, Recipe r,
            ConcreteProg& child, int budget, int* first_score = nullptr) {
    Rng rng(r.seed);
    TraceInfo info = trace;
    child = parent;
    int cost = INF_COST;
    int steps = 0;
    for (int operation : {r.first,r.second,r.third}) {
        if (operation < 0) break;
        if (!atom(child,info,rng,operation)) return INF_COST;
        cost = eval_and_verify_classical(child);
        if (!steps && first_score) *first_score=cost;
        if (cost > budget || !build_trace_info(child,info)) return INF_COST;
        ++steps;
    }
    if (r.repack) {
        reroute_to_cheapest_replicas(child);
        cost = eval_and_verify_classical(child);
        cost = ssa_tier_repack_concrete(child,cost);
    }
    return cost;
}

std::string layout_bucket(const ConcreteProg& p, const TraceInfo& t) {
    std::string key;
    // Group by ordered capture identity and the reads served by each capture.
    // Arithmetic order is still the graph's primary deduplication key.
    for (int i=0;i<p.n_ops;++i) if (p.ops[i].kind==OP_COPY) {
        unsigned tag=t.sem_tag[32+i];
        key.push_back(tag&255);
        key.push_back(tag>>8);
        key.push_back(t.nreads[32+i]);
        key.push_back(ADDR_COST[p.ops[i].dst]);
    }
    return key;
}

int main(int argc, char** argv) {
    if (argc == 10 && std::string(argv[1]) == "replay") {
        auto p = parse_concrete_ir(read_text_file(argv[2]));
        TraceInfo t;
        if (!build_trace_info(p,t)) return 3;
        Recipe r{std::stoull(argv[3]),std::stoi(argv[4]),std::stoi(argv[5]),
                 std::stoi(argv[6]),std::stoi(argv[7]) != 0};
        ConcreteProg q;
        int score=execute(p,t,r,q,std::stoi(argv[8]));
        if (score==INF_COST) return 4;
        std::ofstream(argv[9]) << emit_concrete_ir(q) << '\n';
        return 0;
    }
    if (argc != 6) return 2;
    auto root = parse_concrete_ir(read_text_file(argv[1]));
    TraceInfo root_trace;
    if (!build_trace_info(root,root_trace)) return 3;
    int base=eval_and_verify_classical(root);
    const std::string prefix=argv[2];
    Rng rng(std::stoull(argv[3]));
    double seconds=std::stod(argv[4]);
    int variant=std::stoi(argv[5]);
    const int budget=base+(variant==0?9:14);
    auto start=std::chrono::steady_clock::now();
    auto elapsed=[&]{return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
    std::ofstream archive(prefix+".irs"), near(prefix+".near"), graph(prefix+".tsv");
    std::vector<State> states;
    std::vector<std::vector<size_t>> buckets;
    std::unordered_map<std::string,size_t> layout_ids, vertex_ids;
    std::unordered_map<size_t,std::vector<std::string>> retained;
    std::unordered_set<std::string> near_shapes;
    std::unordered_set<uint64_t> edges;
    long valid=0, roots=0, trial=0, near_count=0, direct_valid=0;
    int best=base, direct_best=INF_COST;
    size_t queue=0;
    auto save = [&](const ConcreteProg& p,int cost,size_t parent,Recipe r) {
        TraceInfo t;
        if (!build_trace_info(p,t)) return;
        auto arithmetic=arithmetic_key(p,t);
        auto shape=layout_bucket(p,t);
        auto feature=fanout_key(p,t);
        if (cost>base) {
            if (near_count<2000 && cost<=base+4 && near_shapes.insert(shape).second) {
                near << parent << '\t' << cost << "\ttransfer\t" << r.seed << '\t'
                     << r.first << '\t' << r.second << '\t' << r.third << '\t' << r.repack
                     << '\n' << emit_concrete_ir(p) << "\nEND\n";
                near.flush();
                ++near_count;
            }
            return;
        }
        auto known=vertex_ids.find(arithmetic);
        if (known==vertex_ids.end() && states.size()>=11000 && layout_ids.contains(shape) && cost==base) return;
        auto [v,fresh]=vertex_ids.emplace(arithmetic,vertex_ids.size());
        auto& plans=retained[v->second];
        if (cost==base && (plans.size()>=3 || std::find(plans.begin(),plans.end(),feature)!=plans.end())) return;
        auto [b,new_bucket]=layout_ids.emplace(shape,buckets.size());
        if (new_bucket) buckets.emplace_back();
        if (cost==base && !new_bucket && buckets[b->second].size()>=90) {
            if (fresh) vertex_ids.erase(v);
            return;
        }
        plans.push_back(std::move(feature));
        size_t id=states.size();
        int depth=id ? states[parent].depth+1 : 0;
        states.push_back({p,v->second,depth});
        buckets[b->second].push_back(id);
        archive << id << '\t' << v->second << '\t' << cost << '\n'
                << emit_concrete_ir(p) << "\nEND\n";
        archive.flush();
        if (id) {
            graph << parent << '\t' << id << "\ttransfer\t" << r.seed << '\t'
                  << r.first << '\t' << r.second << '\t' << r.third << '\t'
                  << r.repack << '\t' << budget << '\n';
            graph.flush();
        }
        if (cost<best) {
            best=cost;
            std::ofstream(prefix+".best.ir") << emit_concrete_ir(p) << '\n';
            std::cout << "EXIT parent=" << parent << " state=" << id << " depth=" << depth
                      << " score=" << cost << std::endl;
        }
    };
    save(root,base,0,Recipe{});
    static constexpr int shaping[]={2,3,4,5,6};
    static constexpr int relief[]={0,1,4,6,7,8,9};
    while (elapsed()<seconds && best>=base) {
        size_t id=0;
        if (trial>=24000 && trial%17!=0) {
            if (trial%160==1 && queue<states.size()) id=queue++;
            else {
                auto& b=buckets[rng.bounded(buckets.size())];
                id=b[rng.bounded(b.size())];
            }
        }
        const auto parent=states[id].program;
        TraceInfo info;
        if (!build_trace_info(parent,info)) return 4;
        ++trial;
        bool direct=trial<=24000 || trial%17==0;
        int first=direct ? rng.bounded(10) :
            variant==0 ? shaping[rng.bounded(std::size(shaping))] : rng.bounded(10);
        int second=direct ? -1 : relief[rng.bounded(std::size(relief))];
        int third=direct || rng.bounded(3) ? -1 : relief[rng.bounded(std::size(relief))];
        Recipe r{rng.next_u64(),first,second,third,!direct && rng.bounded(9)==0};
        ConcreteProg child;
        int primitive=INF_COST;
        int score=execute(parent,info,r,child,budget,&primitive);
        if (id==0) {
            ++roots;
            if (primitive<INF_COST) {
                ++direct_valid;
                direct_best=std::min(direct_best,primitive);
            }
        }
        if (score<INF_COST) {
            ++valid;
            save(child,score,id,r);
        }
        if (trial%200000==0)
            std::cout << "PROGRESS seconds=" << elapsed() << " trials=" << trial
                      << " valid=" << valid << " vertices=" << vertex_ids.size()
                      << " states=" << states.size() << " buckets=" << buckets.size()
                      << " near=" << near_count << " root_atoms=" << roots
                      << " direct_valid=" << direct_valid << " direct_best=" << direct_best << std::endl;
    }
    std::cout << "DONE seconds=" << elapsed() << " trials=" << trial << " valid=" << valid
              << " vertices=" << vertex_ids.size() << " states=" << states.size()
              << " buckets=" << buckets.size() << " near=" << near_count << " root_atoms=" << roots
              << " direct_valid=" << direct_valid << " direct_best=" << direct_best
              << " best=" << best << std::endl;
}
