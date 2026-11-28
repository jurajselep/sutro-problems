#include "graph_lib.hpp"

struct Vertex {
    ConcreteProg p;
    int depth;
    int visits = 0;
};
int main(int argc, char** argv) {
    if (argc != 5) return 2;
    ConcreteProg root = parse_concrete_ir(read_text_file(argv[1]));
    int base = eval_and_verify_classical(root);
    if (base != 665) return 3;
    TraceInfo root_trace;
    if (!build_trace_info(root,root_trace)) return 3;
    std::vector<Vertex> vertices{{root,0}};
    std::unordered_map<Order,int> ids{{arithmetic_order(root,root_trace),0}};
    std::ofstream archive(std::string(argv[2])+".irs"), edges(std::string(argv[2])+".edges");
    std::ofstream near(std::string(argv[2])+".near.irs");
    std::unordered_set<std::string> near_routes;
    int near_samples=0;
    std::array<uint64_t,5> mode_counts{}, mode_legal{};
    std::array<int,5> mode_best{INF_COST,INF_COST,INF_COST,INF_COST,INF_COST};
    Rng rng(std::stoull(argv[3]));
    double seconds = std::stod(argv[4]);
    auto start = std::chrono::steady_clock::now();
    auto elapsed = [&] {return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
    auto emit = [&](int id, int cost, const ConcreteProg& p) {
        auto ir = emit_concrete_ir(p);
        if (score_4x4_exact(ir) != cost) throw std::runtime_error("native disagreement");
        archive << "IR " << id << ' ' << cost << '\n' << ir << "END\n";
        archive.flush();
    };
    emit(0,base,root);
    int max_depth = 0, single_best = INF_COST, compound_best = INF_COST;
    uint64_t trials = 0, legal = 0, repacks = 0, nedge = 0, direct = 0;
    int best = base;
    for (int epoch = 0; elapsed() < seconds; ++epoch) {
        int parent = epoch % 7 == 0 ? 0 : rng.bounded(vertices.size());
        auto [program,depth,visits] = vertices[parent];
        if (visits > 0 && parent != 0 && rng.bounded(3)) {
            parent = rng.range(std::max(0,int(vertices.size())-250),vertices.size()-1);
            program = vertices[parent].p;
            depth = vertices[parent].depth;
        }
        ++vertices[parent].visits;
        TraceInfo trace;
        if (!build_trace_info(program,trace)) return 4;
        Frame frame(program,trace);
        int n = program.n_ops;
        for (int j = 0; j < 96; ++j) {
            bool single = !parent && (j < 20 || epoch % 13 == 0);
            int mode = single ? rng.bounded(3) : rng.bounded(5);
            int a = rng.bounded(n), b = rng.bounded(n), d = rng.range(1,10);
            if (rng.bounded(2)) d = -d;
            if (mode == 1 || mode == 4) {
                a = frame.stages[rng.bounded(frame.stages.size())];
                b = frame.stages[rng.bounded(frame.stages.size())];
            }
            if (!single && std::abs(a-b) < 12) continue;
            int route = single ? 0 : rng.bounded(4);
            Move m{mode,a,single?-1:b,d,rng.range(1,5),route};
            uint64_t repair_seed = rng.next_u64();
            Rng repair_rng(repair_seed);
            ++trials;
            ++mode_counts[mode];
            ConcreteProg q;
            if (!packet(program,trace,frame,m,repair_rng,q)) continue;
            int cost = eval_and_verify_classical(q);
            if (cost >= INF_COST) continue;
            ++legal;
            ++mode_legal[mode];
            if (single) ++direct;
            bool packed = false;
            const bool already_rerouted = (mode == 4);
            if (cost <= base+8 && (cost != base || rng.bounded(5)==0)) {
                if (!already_rerouted) reroute_to_cheapest_replicas(q);
                cost = eval_and_verify_classical(q);
                cost = ssa_tier_repack_concrete(q,cost);
                ++repacks;
                packed = true;
            }
            if (single) single_best = std::min(single_best,cost);
            else compound_best = std::min(compound_best,cost);
            mode_best[mode] = std::min(mode_best[mode],cost);
            if (cost > base) {
                // Retain the exact route on stratified near misses, so exact
                // allocation can look for exits missed by incremental repacking.
                if (near_samples < 6000 && cost <= base+3 &&
                        rng.bounded(mode >= 3 ? 8 : 35)==0) {
                    TraceInfo nt;
                    if (!build_trace_info(q,nt)) return 7;
                    std::string sig;
                    for (int i=0; i<q.n_ops; ++i) {
                        sig.push_back(q.ops[i].kind);
                        sig.push_back(nt.op_s1_ssa[i]);
                        sig.push_back(nt.op_s2_ssa[i]);
                    }
                    if (near_routes.insert(sig).second) {
                        const auto ir = emit_concrete_ir(q);
                        if (score_4x4_exact(ir) != cost) return 8;
                        near << "IR " << near_samples++ << ' ' << cost << '\n' << ir << "END\n";
                    }
                }
                continue;
            }
            TraceInfo child;
            if (!build_trace_info(q,child)) return 5;
            Order key = arithmetic_order(q,child);
            int id;
            if (cost < base) {
                if (cost >= best) continue;
                best = cost;
                id = -best;
                emit(id,cost,q);
                std::ofstream(std::string(argv[2])+".exit.ir") << emit_concrete_ir(q);
                std::cout << "EXIT " << cost << " parent=" << parent << " depth=" << depth << std::endl;
            } else {
                if (vertices.size() >= 33001 && !ids.count(key)) continue;
                auto [it, added] = ids.try_emplace(std::move(key),vertices.size());
                id = it->second;
                if (!added) {
                    if (id != parent && emit_concrete_ir(q) == emit_concrete_ir(vertices[id].p)) {
                        edges << parent << ' ' << id << ' ' << depth+1 << ' ' << m.mode << ' '
                              << m.first << ' ' << m.second << ' ' << m.displacement << ' ' << m.width
                              << ' ' << m.route << ' ' << repair_seed << ' ' << packed << '\n';
                        ++nedge;
                    }
                    continue;
                }
                vertices.push_back({q,depth+1});
                max_depth = std::max(max_depth,depth+1);
                emit(id,cost,q);
            }
            ++nedge;
            edges << parent << ' ' << id << ' ' << depth+1 << ' ' << m.mode << ' ' << m.first
                  << ' ' << m.second << ' ' << m.displacement << ' ' << m.width << ' ' << m.route
                  << ' ' << repair_seed << ' ' << packed << '\n';
            edges.flush();
        }
        if (epoch % 1000 == 0) {
            std::cout << "progress " << elapsed() << " trials=" << trials << " legal=" << legal
                      << " direct=" << direct << " single_best=" << single_best << " compound_best="
                      << compound_best << " repacks=" << repacks << " vertices=" << vertices.size()
                      << " edges=" << nedge << " depth=" << max_depth << std::endl;
        }
    }
    for (int mode=0; mode<5; ++mode)
        std::cout << "MODE " << mode << " trials=" << mode_counts[mode] << " legal=" << mode_legal[mode]
                  << " best=" << mode_best[mode] << '\n';
    std::cout << "NEAR " << near_samples << '\n';
    std::cout << "DONE " << elapsed() << " trials=" << trials << " legal=" << legal
              << " direct=" << direct << " single_best=" << single_best << " compound_best="
              << compound_best << " repacks=" << repacks << " vertices=" << vertices.size()
              << " edges=" << nedge << " depth=" << max_depth << std::endl;
}
