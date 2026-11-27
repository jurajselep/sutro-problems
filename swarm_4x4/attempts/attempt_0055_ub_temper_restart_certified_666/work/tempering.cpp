// Reuse native physical moves and semantic validation from search.cpp.
#define main single_chain_main
#include "search.cpp"
#undef main

struct Replica {
    ConcreteProg program;
    TraceInfo trace;
    int cost;
    double temperature;
};

int main(int argc, char** argv) {
    if (argc != 7) return 2;
    Rng rng(std::stoull(argv[1]));
    const double limit = std::stod(argv[2]);
    const std::string prefix = argv[3];
    const std::array temperatures{0.08, 0.25, 0.45, 0.62, 0.82, 1.06};
    std::array<Replica, 6> replicas;
    ConcreteProg best{};
    int best_cost = INF_COST;
    for (size_t i = 0; i < replicas.size(); ++i) {
        std::string raw = read_text_file(argv[4 + i % 3]);
        auto& r = replicas[i];
        r.program = parse_concrete_ir(raw);
        r.cost = eval_and_verify_classical(r.program);
        if (r.cost != score_4x4_exact(raw) || !build_trace_info(r.program, r.trace)) return 3;
        r.temperature = temperatures[i];
        if (r.cost < best_cost) {
            best = r.program;
            best_cost = r.cost;
        }
    }

    const auto start = std::chrono::steady_clock::now();
    const auto elapsed = [&]() {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    };
    uint64_t valid = 0, checked = 0, compounds = 0, swaps = 0;
    int copy_min = MAX_COPIES, copy_max = 0;
    std::unordered_set<uint64_t> saved;
    std::map<int, size_t> saved_at;
    for (unsigned epoch = 0; elapsed() < limit; ++epoch) {
        if (epoch && epoch%128==0) std::cout << "progress seconds=" << elapsed() << " checked=" << checked << " best=" << best_cost << std::endl;
        for (size_t i = 0; i < replicas.size(); ++i) {
            auto& r = replicas[i];
            for (unsigned step = 0; step < 768; ++step) {
                auto candidate = r.program;
                auto trace = r.trace;
                int cost = r.cost, successful = 0;
                int depth = (rng.bounded(6) == 0) ? rng.range(2, 6) : 1;
                for (int sub = 0; sub < depth; ++sub) {
                    auto moved = candidate;
                    if (!propose(moved, trace, rng, 3)) continue;
                    ++checked;
                    int score = eval_and_verify_classical(moved);
                    if (score >= INF_COST) continue;
                    ++valid;
                    if (score > r.cost + 20) continue;
                    candidate = moved;
                    cost = score;
                    if (!build_trace_info(candidate, trace)) return 4;
                    ++successful;
                }
                if (!successful) continue;
                if (cost >= r.cost && cost <= r.cost + 10 &&
                        (successful > 1 || rng.bounded(32) == 0)) {
                    reroute_to_cheapest_replicas(candidate);
                    cost = ssa_tier_repack_concrete(candidate, eval_and_verify_classical(candidate));
                    if (!build_trace_info(candidate, trace)) return 5;
                }
                int delta = cost - r.cost;
                if (delta > 0 && rng.uniform01() >= std::exp(-delta / r.temperature)) continue;
                r.program = candidate;
                r.trace = trace;
                r.cost = cost;
                copy_min = std::min(copy_min, trace.n_copies);
                copy_max = std::max(copy_max, trace.n_copies);
                if (successful >= 2 && delta == 0) ++compounds;
                if (cost > best_cost + 2 || saved_at[cost] >= 160) continue;
                const auto sig = structural_signature(candidate, trace);
                if (!saved.insert(sig).second) continue;
                const auto ir = emit_concrete_ir(candidate);
                if (score_4x4_exact(ir) != cost) return 6;

                ++saved_at[cost];
                if (cost < best_cost) {
                    best_cost = cost;
                    best = candidate;
                    std::ofstream(prefix + ".ir") << ir;
                    std::cout << "best=" << cost << " time=" << elapsed() << std::endl;
                }
            }
        }
        for (size_t i = epoch % 2; i + 1 < replicas.size(); i += 2) {
            auto& a = replicas[i];
            auto& b = replicas[i + 1];
            double log_ratio = (1 / a.temperature - 1 / b.temperature) * (a.cost - b.cost);
            if (log_ratio >= 0 || rng.uniform01() < std::exp(log_ratio)) {
                std::swap(a.program, b.program);
                std::swap(a.trace, b.trace);
                std::swap(a.cost, b.cost);
                ++swaps;
            }
        }
        // Preserve an elite anchor while allowing the hotter replicas to keep walking.
        if (epoch % 64 == 63) {
            auto& r = replicas.front();
            r.program = best;
            r.cost = best_cost;
            if (!build_trace_info(r.program, r.trace)) return 7;
        }
    }
    const double dt = elapsed();
    std::cout << "DONE seconds=" << dt << " checked=" << checked << " valid=" << valid
              << " valid_per_second=" << valid / dt << " swaps=" << swaps
              << " neutral_compounds=" << compounds << " copies=" << copy_min
              << ".." << copy_max << " best=" << best_cost << std::endl;
}
