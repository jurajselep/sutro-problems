#define APERTURE_LIBRARY
#include "tailfast.cpp"

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    auto p = parse_concrete_ir(read_text_file(argv[1]));
    int max_width = std::stoi(argv[2]);
    long cap = std::stol(argv[3]);
    TraceInfo trace{};
    if (!build_trace_info(p,trace)) return 3;
    int base = eval_and_verify_classical(p);
    for (int w = 2; w <= max_width; ++w) {
        int capped = 0;
        long nodes = 0;
        for (int l = 0; l+w <= p.n_ops; ++l) {
            bool found = false;
            Seam seam(p,trace,l,w,2,cap,true,0,[&](const ConcreteProg& child,int delta) {
                int score = eval_and_verify_classical(child);
                if (score != base-delta || score >= base) throw std::runtime_error("invalid exit");
                std::ofstream("work/direct.best.ir") << emit_concrete_ir(child) << '\n';
                std::cout << "EXIT " << l << ' ' << w << ' ' << score << std::endl;
                return found = true;
            });
            seam.run();
            if (found) return 0;
            capped += seam.aborted;
            nodes += seam.nodes;
        }
        std::cout << "width=" << w << " seams=" << p.n_ops-w+1
                  << " capped=" << capped << " nodes=" << nodes << std::endl;
    }
}
