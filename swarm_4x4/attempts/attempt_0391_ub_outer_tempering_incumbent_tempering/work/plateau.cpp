#define main old_native_main
#include "../../attempt_0055_ub_temper_restart_certified_666/work/search.cpp"
#undef main
#include <deque>

using Order = std::array<int, MAX_OPS>;

std::string arithmetic_key(const ConcreteProg& p, const TraceInfo& t) {
    std::string key;
    for (int i = 0; i < p.n_ops; ++i) {
        if (p.ops[i].kind == OP_COPY) continue;
        unsigned tag = t.sem_tag[32 + i];
        key.push_back(tag & 255);
        key.push_back(tag >> 8);
    }
    return key;
}

bool replay(const ConcreteProg& p, const TraceInfo& t, const Order& order,
            bool slots, ConcreteProg& q) {
    int pending[MAX_TAGS]{};
    uint64_t replicas[MAX_TAGS]{};
    uint8_t a[MAX_OPS], b[MAX_OPS];
    uint16_t mem[64]{};
    uint16_t lhs[MAX_OPS], rhs[MAX_OPS];
    int count = p.n_ops;
    uint64_t safe = ((1ULL << 45) - 1) ^ 1;
    for (int u = 0; u < 32; ++u) {
        int addr = p.in_addr[u], tag = tag_input(u);
        mem[addr] = tag;
        replicas[tag] = 1ULL << addr;
    }
    for (int i = 0; i < count; ++i) {
        lhs[i] = t.sem_tag[t.op_s1_ssa[i]];
        rhs[i] = p.ops[i].kind == OP_COPY ? 0 : t.sem_tag[t.op_s2_ssa[i]];
        ++pending[lhs[i]];
        if (rhs[i]) ++pending[rhs[i]];
    }
    for (int c = 0; c < 16; ++c) ++pending[tag_subsum(c, 15)];
    for (int tag = 1; tag <= 32; ++tag)
        if (pending[tag]) safe &= ~replicas[tag];

    q = p;
    auto released = [&](int tag) {
        if (--pending[tag] == 0) safe |= replicas[tag];
    };
    for (int i = 0; i < count; ++i) {
        int k = order[i];
        int l = lhs[k], r = rhs[k], dest = t.sem_tag[32 + k];
        if (!replicas[l] || (r && !replicas[r])) return false;
        a[i] = std::countr_zero(replicas[l]);
        b[i] = r ? std::countr_zero(replicas[r]) : 0;
        released(l);
        if (r) released(r);
        uint64_t admissible = safe | replicas[dest];
        if (!admissible) return false;
        int address = p.ops[slots ? i : k].dst;
        if (!(admissible & (1ULL << address))) address = std::countr_zero(admissible);
        uint64_t bit = 1ULL << address;
        int overwritten = mem[address];
        replicas[overwritten] &= ~bit;
        if (overwritten && pending[overwritten] && std::has_single_bit(replicas[overwritten]))
            safe &= ~replicas[overwritten];
        mem[address] = dest;
        replicas[dest] |= bit;
        if (pending[dest] && std::has_single_bit(replicas[dest])) safe &= ~bit;
        else safe |= replicas[dest];
        q.ops[i] = {p.ops[k].kind, uint8_t(address), a[i], b[i]};
    }
    for (int c = 0; c < 16; ++c) {
        auto mask = replicas[tag_subsum(c, 15)];
        if (!mask) return false;
        q.out_addr[c] = std::countr_zero(mask);
    }
    return true;
}

void relocate(Order& order, int from, int to) {
    if (from < to) std::rotate(order.begin()+from, order.begin()+from+1, order.begin()+to+1);
    else std::rotate(order.begin()+to, order.begin()+from, order.begin()+from+1);
}

struct Vertex {
    std::vector<size_t> layouts;
};
struct State {
    ConcreteProg program;
    size_t vertex;
    int depth;
};

std::string fanout_key(const ConcreteProg& p, const TraceInfo& t) {
    std::string key;
    int rank = 0;
    for (int i = 0; i < p.n_ops; ++i) {
        if (p.ops[i].kind != OP_COPY) { ++rank; continue; }
        unsigned sem = t.sem_tag[32+i];
        key.push_back(sem & 255);
        key.push_back(sem >> 8);
        key.push_back(rank);
        key.push_back(t.nreads[32+i]);
        key.push_back(ADDR_COST[p.ops[i].dst]);
    }
    return key;
}

#ifndef PLATEAU_HELPERS_ONLY
int main(int argc, char** argv) {
    if (argc != 6) return 2;
    auto root = parse_concrete_ir(read_text_file(argv[1]));
    const int base = eval_and_verify_classical(root);
    const std::string prefix = argv[2];
    Rng rng(std::stoull(argv[3]));
    double seconds = std::stod(argv[4]);
    int trials = std::stoi(argv[5]);
    auto start = std::chrono::steady_clock::now();
    auto elapsed = [&] {
        return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    };
    std::ofstream graph(prefix+".tsv");
    std::ofstream archive(prefix+".irs");
    std::ofstream close(prefix+".near");
    std::unordered_map<std::string, size_t> vertices_by_order;
    std::vector<Vertex> vertices;
    std::vector<State> states;
    std::vector<std::string> features;
    std::unordered_set<std::string> near_seen;
    std::unordered_set<uint64_t> edges;
    int best = base;
    long attempted = 0, valid = 0, direct = 0;
    auto add = [&](const ConcreteProg& q, int score, size_t parent,
                   std::string label, const Order* order, int slots) {
        TraceInfo t;
        if (!build_trace_info(q, t)) throw std::runtime_error("invalid trace");
        auto key = arithmetic_key(q, t);
        auto [vi, fresh] = vertices_by_order.emplace(key, vertices.size());
        size_t v = vi->second;
        if (fresh) vertices.emplace_back();
        auto f = fanout_key(q, t);
        auto& layouts = vertices[v].layouts;
        auto found = std::find_if(layouts.begin(), layouts.end(), [&](size_t id) {
            return features[id] == f && emit_concrete_ir(states[id].program) == emit_concrete_ir(q);
        });
        size_t id = states.size();
        bool saved = false;
        if (found != layouts.end()) id = *found;
        else if (score < base || (layouts.size() < 3 && std::none_of(
            layouts.begin(), layouts.end(), [&](size_t i) { return features[i] == f; }))) {
            archive << id << '\t' << v << '\t' << score << '\n' << emit_concrete_ir(q) << "\nEND\n";
            archive.flush();
            int depth = states.empty() ? 0 : states[parent].depth + 1;
            layouts.push_back(id);
            states.push_back({q,v,depth});
            features.push_back(std::move(f));
            saved = true;
        } else return;
        uint64_t edge = (uint64_t(parent) << 32) | id;
        if (id && parent != id && edges.insert(edge).second) {
            graph << parent << '\t' << id << '\t' << label << '\t' << slots;
            if (order) for (int i = 0; i < q.n_ops; ++i) graph << (i ? ',' : '\t') << (*order)[i];
            graph << '\n';
            if (saved) graph.flush();
        }
        if (score < best) {
            best = score;
            std::ofstream(prefix+".best.ir") << emit_concrete_ir(q) << '\n';
            std::cout << "EXIT " << parent << " -> " << id << " depth " << states[id].depth
                      << " cost " << score << " via " << label << std::endl;
        }
    };

    add(root, base, 0, "root", nullptr, 0);
    auto run = [&](size_t parent, const ConcreteProg& p, const TraceInfo& t,
                   const Order& order, const char* move, int slots) {
        ++attempted;
        ConcreteProg q;
        if (!replay(p,t,order,slots,q)) return;
        ++valid;
        int score = eval_and_verify_classical(q);
        if (score <= base) add(q,score,parent,move,&order,slots);
        else if (score <= base+5 && near_seen.size() < 1800) {
            TraceInfo child;
            if (!build_trace_info(q,child)) throw std::runtime_error("invalid near trace");
            auto fingerprint = arithmetic_key(q,child) + fanout_key(q,child);
            if (near_seen.insert(fingerprint).second) {
                close << parent << '\t' << score << '\t' << move << '\t' << slots << '\t';
                for (int i=0; i<q.n_ops; ++i) close << (i ? "," : "") << order[i];
                close << '\n' << emit_concrete_ir(q) << "\nEND\n";
                close.flush();
            }
        }
    };
    TraceInfo rt;
    build_trace_info(root, rt);
    Order identity{};
    std::iota(identity.begin(), identity.end(), 0);
    for (int i=0;i<root.n_ops;++i) for (int j=0;j<root.n_ops;++j) {
        if (i==j) continue;
        Order order=identity;
        relocate(order,i,j);
        run(0,root,rt,order,"single-relocate",0);
        if (i<j && i+1!=j) {
            order=identity;
            std::swap(order[i],order[j]);
            run(0,root,rt,order,"single-swap",0);
        }
    }
    direct=attempted;
    std::cout << "DIRECT attempts=" << direct << " valid=" << valid << " vertices=" << vertices.size()
              << " layouts=" << states.size() << " best=" << best << std::endl;
    size_t cursor = 0, expanded = 0;
    while (elapsed() < seconds && best >= base) {
        size_t id = cursor < states.size() && cursor % 4 != 3 ? cursor : rng.bounded(states.size());
        if (cursor < states.size() && cursor % 4 == 3) id = cursor;
        ++cursor;
        ++expanded;
        const auto p = states[id].program;
        TraceInfo t;
        build_trace_info(p,t);
        int copies[MAX_OPS], ncopy=0;
        for (int i=0;i<p.n_ops;++i) if (p.ops[i].kind==OP_COPY) copies[ncopy++]=i;
        for (int iter=0;iter<trials && best>=base;++iter) {
            Order order=identity;
            int kind=rng.bounded(5);
            int left=rng.bounded(p.n_ops-3);
            int right=std::min(p.n_ops,left+int(rng.range(4,25)));
            const char* name;
            if (kind==0) {
                // Stable interleaving of two output-cell packets. Their consumers
                // can cross intervening instructions without moving that spine.
                int c1=rng.bounded(16), c2=rng.bounded(16);
                if (c1==c2) continue;
                int slots[MAX_OPS], a[MAX_OPS], b[MAX_OPS], n=0, na=0, nb=0;
                for (int i=left;i<right;++i) {
                    int tag=t.sem_tag[32+i];
                    if (!is_subsum_tag(tag)) continue;
                    int cell=subsum_cell(tag);
                    if (cell==c1) { slots[n++]=i; a[na++]=i; }
                    if (cell==c2) { slots[n++]=i; b[nb++]=i; }
                }
                if (n<3 || !na || !nb) continue;
                int ai=0, bi=0;
                for (int j=0;j<n;++j)
                    order[slots[j]]=(bi==nb || (ai<na && rng.bounded(2))) ? a[ai++] : b[bi++];
                name="cell-interleave";
            } else if (kind==1) {
                // Move a capture and independently retime a nearby arithmetic
                // consumer. Replica replay permits rebinding either reader.
                int from=copies[rng.bounded(ncopy)];
                int to=std::clamp(from+rng.range(-8,8),0,p.n_ops-1);
                int i=std::clamp(from+rng.range(-9,9),0,p.n_ops-1);
                int j=std::clamp(i+rng.range(-6,6),0,p.n_ops-1);
                if (from==to || i==j || p.ops[i].kind==OP_COPY) continue;
                relocate(order,from,to);
                auto where=std::find(order.begin(),order.begin()+p.n_ops,i);
                relocate(order,where-order.begin(),j);
                name="capture-consumer";
            } else if (kind==2) {
                int middle=left+rng.range(1,right-left-1);
                int end=middle+rng.range(1,right-middle);
                std::rotate(order.begin()+left,order.begin()+middle,order.begin()+end);
                int i=std::clamp(middle+rng.range(-5,5),0,p.n_ops-2);
                std::swap(order[i],order[i+1]);
                name="rotate-cross";
            } else if (kind==3) {
                // Interleave two capture episodes, preserving each episode's
                // internal order while letting dependent uses follow its copy.
                int k=rng.bounded(ncopy-1);
                int start=copies[k], split=copies[k+1];
                int stop= k+2<ncopy ? copies[k+2] : p.n_ops;
                if (stop-start>28) continue;
                int a=start,b=split;
                for (int i=start;i<stop;++i)
                    order[i]=(b==stop || (a<split && rng.bounded(2))) ? a++ : b++;
                name="capture-interleave";
            } else {
                int a=rng.bounded(p.n_ops-1), b=rng.bounded(p.n_ops-1);
                if (std::abs(a-b)<2) continue;
                std::swap(order[a],order[a+1]);
                std::swap(order[b],order[b+1]);
                name="two-seam-swaps";
            }
            if (std::equal(order.begin(),order.begin()+p.n_ops,identity.begin())) continue;
            run(id,p,t,order,name,rng.bounded(5)==0);
        }
        if (expanded%100==0)
            std::cout << "PROGRESS seconds=" << elapsed() << " moves=" << attempted
                      << " valid=" << valid << " vertices=" << vertices.size()
                      << " layouts=" << states.size() << " edges=" << edges.size() << " near="
                      << near_seen.size() << " expanded=" << expanded << std::endl;
    }
    std::cout << "DONE seconds=" << elapsed() << " moves=" << attempted << " valid=" << valid
              << " vertices=" << vertices.size() << " layouts=" << states.size()
              << " edges=" << edges.size() << " near=" << near_seen.size() << " expanded=" << expanded
              << " best=" << best << std::endl;
}

#endif
