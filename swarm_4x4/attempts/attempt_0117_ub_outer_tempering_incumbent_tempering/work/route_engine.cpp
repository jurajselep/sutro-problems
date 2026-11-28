#define main previous_main
#include "../../attempt_0055_ub_temper_restart_certified_666/work/search.cpp"
#undef main

struct Replica {
    int gap;
    unsigned readers;
    int parent;
    int prefer;
};

// Replace an input's complete copy DAG while leaving every other SSA edge intact.
bool resplit(ConcreteProg& program, const TraceInfo& trace, Rng& rng) {
    const int input = rng.bounded(32);
    const int tag = tag_input(input);
    std::array<int, 4> reads;
    int count = 0, removed = 0;
    for (int k = 0; k < program.n_ops; ++k) {
        if (program.ops[k].kind == OP_COPY && trace.sem_tag[32+k] == tag) {
            ++removed;
        } else if (trace.sem_tag[trace.op_s1_ssa[k]] == tag ||
                  (trace.op_s2_ssa[k] >= 0 &&
                   trace.sem_tag[trace.op_s2_ssa[k]] == tag)) {
            if (count == 4) return false;
            reads[count++] = k;
        }
    }
    if (count != 4) return false;
    const int stages = rng.bounded(3);
    const int n = program.n_ops;
    if (n + stages - removed > MAX_OPS) return false;
    std::array<Replica,2> repl;
    unsigned used = 0;
    for (int i = 0; i < stages; ++i) {
        unsigned mask = rng.range(1,15) & ~used;
        if (!mask) return false;
        used |= mask;
        int due = reads[std::countr_zero(mask)];
        int gap = rng.bounded(4) ? rng.range(std::max(0,due-7),due) : 0;
        repl[i] = {gap, mask, 0, rng.bounded(5) ? rng.range(1,4) : rng.range(5,25)};
    }
    if (stages == 2) {
        if (repl[0].gap > repl[1].gap) std::swap(repl[0],repl[1]);
        if (rng.bounded(2)) repl[1].parent = 1;
    }
    const auto id = [&](int replica) { return replica ? 32+n+replica-1 : input; };
    std::vector<SsaNode> nodes;
    nodes.reserve(n + stages - removed);
    int r = 0;
    for (int k = 0; k < n; ++k) {
        for (int i = 0; i < stages; ++i)
            if (repl[i].gap == k)
                nodes.push_back({OP_COPY,id(i+1),id(repl[i].parent),-1,
                                 static_cast<uint8_t>(repl[i].prefer)});
        auto op = program.ops[k];
        if (op.kind == OP_COPY && trace.sem_tag[32+k] == tag) continue;
        int lhs = trace.op_s1_ssa[k], rhs = trace.op_s2_ssa[k];
        if (r < 4 && reads[r] == k) {
            int source = input;
            for (int i = 0; i < stages; ++i)
                if ((repl[i].readers >> r) & 1) source = id(i+1);
            if (trace.sem_tag[lhs] == tag) lhs = source;
            if (rhs >= 0 && trace.sem_tag[rhs] == tag) rhs = source;
            ++r;
        }
        nodes.push_back({op.kind,32+k,lhs,rhs,op.dst});
    }
    ConcreteProg out{};
    if (!realize_ssa_with_repair(program.in_addr,nodes,trace.out_ssa,49,rng,out))
        return false;
    program = out;
    return true;
}

int main(int argc, char** argv) {
    if (argc != 6) return 2;
    auto state = parse_concrete_ir(read_text_file(argv[1]));
    auto best = state;
    int cost = eval_and_verify_classical(state), best_cost = cost;
    TraceInfo trace;
    if (cost >= INF_COST || !build_trace_info(state,trace)) return 3;
    Rng rng(std::stoull(argv[2]));
    const double seconds = std::stod(argv[3]);
    const bool fixed = std::stoi(argv[5]);
    const auto start = std::chrono::steady_clock::now();
    auto elapsed = [&] {return std::chrono::duration<double>(
        std::chrono::steady_clock::now()-start).count();};
    uint64_t trials=0, routes=0, legal=0, accepted=0, accepted_routes=0;
    double period = 0;
    while (elapsed() < seconds) {
        if (elapsed() > period + 11) {
            state = best;
            cost = best_cost;
            build_trace_info(state,trace);
            period = elapsed();
        }
        double temperature = (fixed ? 2.0 : 2.6) * std::max(0.0,1-(elapsed()-period)/10);
        const int variant = rng.bounded(100);
        const bool route = variant < (fixed ? 23 : 13);
        auto next = state;
        ++trials;
        routes += route;
        bool ok;
        if (route) ok = resplit(next,trace,rng);
        else if (!fixed) ok = propose(next,trace,rng,3);
        else if (variant < 45) ok = mut_recolor_def(next,trace,rng,49);
        else if (variant < 75) ok = mut_kempe_ssa(next,trace,rng,49);
        else ok = mut_restage(next,trace,rng);
        if (!ok) continue;
        int score = eval_and_verify_classical(next);
        if (score >= INF_COST) continue;
        ++legal;
        if ((route || (trials & 63) == 0) && score <= cost + 30) {
            reroute_to_cheapest_replicas(next);
            score = ssa_tier_repack_concrete(next,eval_and_verify_classical(next));
        }
        if (score >= INF_COST) continue;
        if (score > cost && (temperature == 0 ||
            rng.uniform01() >= std::exp((cost-score)/temperature))) continue;
        if (!build_trace_info(next,trace)) return 4;
        state = next;
        cost = score;
        ++accepted;
        accepted_routes += route;
        if (score >= best_cost) continue;
        best = next;
        best_cost = score;
        const auto ir = emit_concrete_ir(best);
        if (score_4x4_exact(ir) != score) return 5;
        std::ofstream(argv[4]) << ir;
        std::cout << "BEST " << score << " t=" << elapsed()
                  << " route=" << route << std::endl;
    }
    std::cout << "DONE " << best_cost << " trials=" << trials
              << " legal=" << legal << " routes=" << routes
              << " accepted_routes=" << accepted_routes << " accepted=" << accepted
              << std::endl;
}
