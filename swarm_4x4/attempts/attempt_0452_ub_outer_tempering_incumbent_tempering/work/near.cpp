#define APERTURE_LIBRARY
#include "tailfast.cpp"

std::vector<ConcreteProg> samples(const std::string& archive) {
    std::ifstream file(archive);
    std::vector<ConcreteProg> seeds;
    std::string header, line;
    while (std::getline(file,header)) {
        std::string ir;
        while (std::getline(file,line) && line != "END") ir += line + '\n';
        if (line != "END") break;
        if (!header.starts_with("EXIT")) seeds.push_back(parse_concrete_ir(ir));
    }
    return seeds;
}

int main(int argc, char** argv) {
    if (argc != 6) return 2;
    auto seeds = samples(argv[1]);
    if (seeds.empty()) return 3;
    std::ofstream output(argv[2]);
    uint64_t seed = std::stoull(argv[3]);
    double seconds = std::stod(argv[4]);
    int max_orders = std::stoi(argv[5]);
    Rng rng(seed);
    long windows = 0, nodes = 0, cutoffs = 0;
    auto start = std::chrono::steady_clock::now();
    auto elapsed = [&] {
        return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    };
    std::unordered_set<std::string> seen;
    std::unordered_set<Mask> expanded;
    int root_count = 0, best = INF_COST;
    for (size_t trial = 0; elapsed() < seconds && best >= 665 &&
         seen.size() < size_t(max_orders); ++trial) {
        size_t parent = trial < 100 ? 0 : 1 + rng.bounded(seeds.size()-1);
        const auto& p = seeds[parent];
        TraceInfo t{};
        if (!build_trace_info(p,t)) return 3;
        int w = rng.range(8,18);
        int left = trial % 4 == 0 ? p.n_ops-w :
            std::clamp(rng.range(72,109)-w/2,0,p.n_ops-w);
        Mask visit = (Mask(parent) << 16) | (left << 8) | w;
        if (!expanded.insert(visit).second) continue;
        int yielded = 0;
        Seam seam(p,t,left,w,2,65000,false,1,[&](const ConcreteProg& q,int apparent_gain) {
            TraceInfo child{};
            if (!build_trace_info(q,child)) throw std::runtime_error("invalid near candidate");
            int score = eval_and_verify_classical(q);
            if (score != 667-apparent_gain) throw std::runtime_error("incorrect gain");
            if (score == 665) return false;
            if (!seen.insert(order_key(q,child)).second) return false;
            output << seen.size() << ' ' << score << ' ' << parent << ' ' << left << ' ' << w
                   << '\n' << emit_concrete_ir(q) << "\nEND\n";
            if (parent == 0) ++root_count;
            if (score < best) best = score;
            return score < 665 || ++yielded >= 6 || seen.size() >= size_t(max_orders);
        });
        seam.budget += 2;
        seam.run();
        ++windows;
        nodes += seam.nodes;
        cutoffs += seam.aborted;
        if (windows % 150 == 0)
            std::cout << "windows=" << windows << " orders=" << seen.size()
                      << " direct_orders=" << root_count << " nodes=" << nodes
                      << " cutoffs=" << cutoffs << " best=" << best << std::endl;
        if (windows % 25 == 0) output.flush();
    }
    std::cout << "DONE windows=" << windows << " orders=" << seen.size()
              << " direct_orders=" << root_count << " nodes=" << nodes
              << " cutoffs=" << cutoffs << " best=" << best << std::endl;
}
