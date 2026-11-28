#include "graph_lib.hpp"

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    const auto p = parse_concrete_ir(read_text_file(argv[1]));
    TraceInfo trace;
    if (!build_trace_info(p,trace)) return 3;
    Frame frame(p,trace);
    std::ofstream archive(argv[2]);
    int count = 0;
    std::unordered_set<std::string> routes;
    for (int mode=0; mode<3; ++mode) {
        for (int a=0; a<p.n_ops; ++a) {
            if (mode == 1 && p.ops[a].kind != OP_COPY) continue;
            if (mode == 2 && p.ops[a].kind != OP_ADD) continue;
            for (int d=-10; d<=10; ++d) {
                if (!d) continue;
                for (int w=1; w<=(mode == 0 ? 5 : 1); ++w) {
                    ConcreteProg q;
                    Rng r(517);
                    if (!packet(p,trace,frame,{mode,a,-1,d,w,0},r,q)) continue;
                    TraceInfo seen;
                    if (!build_trace_info(q,seen)) return 4;
                    std::string sig;
                    for (int i=0; i<q.n_ops; ++i) {
                        sig.push_back(q.ops[i].kind);
                        sig.push_back(seen.op_s1_ssa[i]);
                        sig.push_back(seen.op_s2_ssa[i]);
                    }
                    if (!routes.insert(sig).second) continue;
                    auto ir = emit_concrete_ir(q);
                    int score = score_4x4_exact(ir);
                    archive << "IR " << count++ << ' ' << score << '\n' << ir << "END\n";
                }
            }
        }
    }
    std::cout << "fixed-route trace count=" << count << '\n';
}
