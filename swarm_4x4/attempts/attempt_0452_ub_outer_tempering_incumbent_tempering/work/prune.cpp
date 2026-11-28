#define main native_search_main
#include "../../attempt_0055_ub_temper_restart_certified_666/work/search.cpp"
#undef main

bool reroute(const ConcreteProg& p, const TraceInfo& t, int omit, ConcreteProg& q) {
    uint64_t replicas[MAX_TAGS]{};
    uint16_t mem[64]{};
    q = p;
    q.n_ops = 0;
    for (int u = 0; u < 32; ++u) {
        int a = p.in_addr[u], tag = tag_input(u);
        mem[a] = tag;
        replicas[tag] = uint64_t{1} << a;
    }
    for (int i = 0; i < p.n_ops; ++i) {
        if (i == omit) continue;
        auto op = p.ops[i];
        auto lhs = replicas[t.sem_tag[t.op_s1_ssa[i]]];
        if (!lhs) return false;
        op.s1 = std::countr_zero(lhs);
        if (op.s2) {
            auto rhs = replicas[t.sem_tag[t.op_s2_ssa[i]]];
            if (!rhs) return false;
            op.s2 = std::countr_zero(rhs);
        }
        uint64_t loc = uint64_t{1} << op.dst;
        replicas[mem[op.dst]] &= ~loc;
        auto value = t.sem_tag[32+i];
        mem[op.dst] = value;
        replicas[value] |= loc;
        q.ops[q.n_ops++] = op;
    }
    for (int c = 0; c < 16; ++c) {
        auto locs = replicas[tag_subsum(c,15)];
        if (!locs) return false;
        q.out_addr[c] = std::countr_zero(locs);
    }
    return true;
}

int main(int argc, char** argv) {
    long trials = 0, legal = 0, orders = 0;
    for (int i = 1; i < argc; ++i) {
        std::ifstream archive(argv[i]);
        std::string header,line;
        while (std::getline(archive,header)) {
            std::string ir;
            while (std::getline(archive,line) && line != "END") ir += line + '\n';
            auto p = parse_concrete_ir(ir);
            TraceInfo t{};
            if (!build_trace_info(p,t)) return 3;
            ++orders;
            for (int omit = -1; omit < p.n_ops; ++omit) {
                if (omit >= 0 && p.ops[omit].kind != OP_COPY) continue;
                ConcreteProg q;
                ++trials;
                if (!reroute(p,t,omit,q)) continue;
                ++legal;
                int score = eval_and_verify_classical(q);
                if (score < 665) {
                    std::ofstream("work/prune.best.ir") << emit_concrete_ir(q) << '\n';
                    std::cout << "EXIT " << argv[i] << " parent=[" << header << "] omitted="
                              << omit << " score=" << score << " trials=" << trials << std::endl;
                    return 0;
                }
            }
        }
        std::cout << "DONE " << argv[i] << " schedules=" << orders << " trials=" << trials
                  << " legal=" << legal << std::endl;
    }
}
