#ifdef PROBE
#include "graph_probe_lib.hpp"
#else
#include "graph_lib.hpp"
#endif

int main(int argc, char** argv) {
    if (argc!=3) return 2;
    std::ifstream archive(argv[1]), edges(argv[2]);
    std::unordered_map<int, ConcreteProg> programs;
    std::unordered_map<int, std::string> canonical;
    std::string header;
    while (std::getline(archive,header)) {
        std::istringstream fields(header);
        std::string mark,line,ir;
        int id,cost;
        if (!(fields>>mark>>id>>cost) || mark!="IR") return 3;
        while (std::getline(archive,line) && line!="END") ir += line+'\n';
        if (line!="END" || score_4x4_exact(ir)!=cost) return 4;
        programs.emplace(id,parse_concrete_ir(ir));
        canonical.emplace(id,std::move(ir));
    }
    int count=0;
    std::unordered_set<std::string> unique_edges;
    while (std::getline(edges,header)) {
        std::istringstream fields(header);
        int parent,child,depth,packed;
        uint64_t seed;
        Move m;
        if (!(fields>>parent>>child>>depth>>m.mode>>m.first>>m.second>>m.displacement
                    >>m.width>>m.route>>seed)) return 5;
        if (!(fields>>packed)) packed=-1;
        auto& p=programs.at(parent);
        TraceInfo trace;
        if (!build_trace_info(p,trace)) return 6;
        Rng rng(seed);
        ConcreteProg q;
        if (!packet(p,trace,Frame(p,trace),m,rng,q)) return 7;
        bool good=packed!=1 && emit_concrete_ir(q)==canonical.at(child);
        if (!good && packed!=0) {
            if (m.mode!=4) reroute_to_cheapest_replicas(q);
            ssa_tier_repack_concrete(q,eval_and_verify_classical(q));
            good=emit_concrete_ir(q)==canonical.at(child);
        }
        if (!good) {
            std::cerr<<"mismatch "<<header<<'\n';
            return 8;
        }
        unique_edges.insert(std::to_string(parent)+":"+std::to_string(child));
        ++count;
    }
    std::cout<<"replayed="<<count<<" unique_directed_edges="<<unique_edges.size()
             <<" scored="<<programs.size()<<'\n';
}
