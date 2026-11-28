// Reuse native physical moves and semantic validation from search.cpp.
#define main single_chain_main
#include "search_paired.cpp"
#undef main

struct Replica {
    ConcreteProg program;
    TraceInfo trace;
    int cost;
    double temperature;
};

int main(int argc, char** argv) {
    if (argc != 6) return 2;
    const auto seed = std::stoull(argv[1]);
    Rng swap_rng(seed);
    const double limit = std::stod(argv[2]);
    const std::string prefix = argv[3];
    const int profile = std::stoi(argv[5]);
    const bool warm = profile == 12 || profile == 14 || profile == 16;
    auto temperatures = warm ? std::array{0.12, 0.38, 0.62, 0.89, 1.18, 1.55}
                             : std::array{0.08, 0.24, 0.43, 0.62, 0.82, 1.06};
    if (profile == 17) temperatures = {0.06, 0.20, 0.35, 0.51, 0.72, 0.98};
    if (profile == 18) temperatures = {0.08, 0.32, 0.55, 0.86, 1.25, 1.72};
    std::vector<Rng> streams;
    std::array<Replica, 6> replicas;
    ConcreteProg best{};
    int best_cost = INF_COST;
    for (size_t i = 0; i < replicas.size(); ++i) {
        std::string raw = read_text_file(argv[4]);
        streams.emplace_back(seed * 10 + i);
        std::cout << "replica=" << i << " seed=" << seed * 10 + i
                  << " temperature=" << temperatures[i] << std::endl;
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
    uint64_t valid_coupled = 0, neutral_coupled = 0, uphill = 0;
    int copy_min = MAX_COPIES, copy_max = 0;
    std::unordered_set<uint64_t> saved;
    std::map<int, size_t> saved_at;
    std::vector<ConcreteProg> elite;
    if (profile >= 17) elite.push_back(best);
    for (unsigned epoch = 0; elapsed() < limit; ++epoch) {
        for (size_t i = 0; i < replicas.size(); ++i) {
            auto& r = replicas[i];
            auto& rng = streams[i];
            for (unsigned step = 0; step < 768; ++step) {
                auto candidate = r.program;
                auto trace = r.trace;
                int cost = r.cost, successful = 0;
                bool used_coupled = false;
                int depth = (rng.bounded(6) == 0) ? rng.range(2, 6) : 1;
                for (int sub = 0; sub < depth; ++sub) {
                    auto moved = candidate;
                    bool coupled = false;
                    const int mode = profile;
                    if (!propose(moved, trace, rng, mode, coupled)) continue;
                    ++checked;
                    int score = eval_and_verify_classical(moved);
                    if (score >= INF_COST) continue;
                    ++valid;
                    valid_coupled += coupled;
                    if (profile >= 13 && coupled && score > r.cost && score <= r.cost + 15 &&
                        rng.bounded(8) == 0) {
                        reroute_to_cheapest_replicas(moved);
                        score = ssa_tier_repack_concrete(moved, eval_and_verify_classical(moved));
                    }
                    if (score > r.cost + 20) continue;
                    used_coupled |= coupled;
                    candidate = moved;
                    cost = score;
                    if (!build_trace_info(candidate, trace)) return 4;
                    ++successful;
                }
                if (!successful) continue;
                if (profile >= 13 && used_coupled && cost > best_cost &&
                    cost <= best_cost + 5 && rng.bounded(24) == 0) {
                    const auto sig = structural_signature(candidate, trace);
                    if (saved_at[cost] < 100 && saved.insert(sig).second) {
                        ++saved_at[cost];
                        const auto raw = emit_concrete_ir(candidate);
                        if (score_4x4_exact(raw) != cost) return 8;
                        std::ofstream(prefix + "_frontier_" + std::to_string(saved.size()) + ".ir") << raw;
                    }
                }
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
                uphill += delta > 0;
                neutral_coupled += used_coupled && delta == 0;
                copy_min = std::min(copy_min, trace.n_copies);
                copy_max = std::max(copy_max, trace.n_copies);
                if (successful >= 2 && delta == 0) ++compounds;
                if (cost >= best_cost && (cost > best_cost + 2 ||
                    saved_at[cost] >= 180 || !used_coupled)) continue;
                const auto sig = structural_signature(candidate, trace);
                if (!saved.insert(sig).second && cost >= best_cost) continue;
                const auto ir = emit_concrete_ir(candidate);
                if (score_4x4_exact(ir) != cost) return 6;
                std::ofstream(prefix + "_" + std::to_string(saved.size()) + ".ir") << ir;
                ++saved_at[cost];
                if (profile >= 17 && cost == best_cost && elite.size() < 180)
                    elite.push_back(candidate);
                if (cost < best_cost) {
                    if (profile >= 17) elite.assign(1, candidate);
                    best_cost = cost;
                    best = candidate;
                    std::ofstream(prefix + ".ir") << ir;
                    std::cout << "best=" << cost << " time=" << elapsed() << " valid=" << valid << std::endl;
                }
            }
        }
        for (size_t i = epoch % 2; i + 1 < replicas.size(); i += 2) {
            auto& a = replicas[i];
            auto& b = replicas[i + 1];
            double log_ratio = (1 / a.temperature - 1 / b.temperature) * (a.cost - b.cost);
            if (log_ratio >= 0 || swap_rng.uniform01() < std::exp(log_ratio)) {
                std::swap(a.program, b.program);
                std::swap(a.trace, b.trace);
                std::swap(a.cost, b.cost);
                ++swaps;
            }
        }
        // Preserve an elite anchor while allowing the hotter replicas to keep walking.
        const unsigned anchor_period = profile == 17 ? 12 : profile == 18 ? 30 : warm ? 96 : 64;
        if (epoch % 64 == 63)
            std::cout << "progress seconds=" << elapsed() << " valid=" << valid
                      << " valid_coupled=" << valid_coupled << " neutral_coupled=" << neutral_coupled
                      << " uphill=" << uphill << " best=" << best_cost << std::endl;
        if (epoch % anchor_period == anchor_period - 1) {
            auto& r = replicas.front();
            r.program = elite.empty() ? best : elite[swap_rng.bounded(elite.size())];
            r.cost = best_cost;
            if (!build_trace_info(r.program, r.trace)) return 7;
        }
    }
    const double dt = elapsed();
    std::cout << "DONE seconds=" << dt << " checked=" << checked << " valid=" << valid
              << " valid_per_second=" << valid / dt << " swaps=" << swaps
              << " valid_coupled=" << valid_coupled << " neutral_coupled=" << neutral_coupled
              << " uphill=" << uphill << " neutral_compounds=" << compounds << " copies=" << copy_min
              << ".." << copy_max << " best=" << best_cost << std::endl;
}
