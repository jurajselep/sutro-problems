#define main previous_search_main
#include "../../attempt_0075_ub_outer_tempering_incumbent_tempering/work/search_v3.cpp"
#undef main

#include <deque>

struct Vertex {
    std::array<ConcreteProg, 2> programs;
    std::array<std::string, 2> stages;
    std::array<unsigned, 2> attempts{};
    unsigned count = 1;
    unsigned depth = 0;
};

struct Stage {
    int copy;
    int tag;
    std::vector<int> products;
};

std::string arithmetic_key(const ConcreteProg& p, const TraceInfo& t) {
    std::string key;
    for (int i = 0; i < p.n_ops; ++i) {
        if (p.ops[i].kind == OP_COPY) continue;
        auto tag = t.sem_tag[32 + i];
        key.push_back(char(tag & 255));
        key.push_back(char(tag >> 8));
    }
    return key;
}

std::string occupancy(const ConcreteProg& p, const TraceInfo& t) {
    std::string key;
    int resident = -1;
    for (int v = 0; v < 32; ++v)
        if (p.in_addr[v] == 1) resident = v;
    for (int i = 0; i < p.n_ops; ++i) {
        if (p.ops[i].kind != OP_COPY) {
            const int occupant = resident >= 0 && t.last_read[resident] >= i+1 ? t.sem_tag[resident] : 0;
            key.push_back(char(occupant & 255));
            key.push_back(char(occupant >> 8));
        }
        if (p.ops[i].dst == 1) resident = 32 + i;
    }
    return key;
}

std::vector<Stage> stages(const ConcreteProg& p, const TraceInfo& t) {
    std::vector<Stage> found;
    for (int i = 0; i < p.n_ops; ++i) {
        if (p.ops[i].kind != OP_COPY || p.ops[i].dst > 4) continue;
        Stage stage{i, t.sem_tag[32 + i], {}};
        for (int j = i + 1; j < p.n_ops; ++j)
            if (p.ops[j].kind == OP_MUL &&
                (t.op_s1_ssa[j] == 32 + i || t.op_s2_ssa[j] == 32 + i))
                stage.products.push_back(j);
        if (!stage.products.empty()) found.push_back(std::move(stage));
    }
    return found;
}

std::string capture_pattern(const ConcreteProg& p, const TraceInfo& t) {
    std::string result;
    for (const auto& cut : stages(p,t)) {
        result.push_back(char(cut.tag));
        std::string consumers;
        for (int i : cut.products) {
            const auto tag = t.sem_tag[32+i];
            consumers.push_back(char(tag & 255));
            consumers.push_back(char(tag >> 8));
        }
        result.push_back(char(consumers.size()));
        result += consumers;
    }
    return result;
}

// Move a value into tier one and evict every overlapping tier-one interval
// to its previous tier. Test exact per-tier capacity through interval coloring.
bool exchange_tier_one(const ConcreteProg& p, const TraceInfo& t, int v, ConcreteProg& out) {
    const int target = ADDR_COST[t.phys_addr[v]];
    if (target == 1 || t.nreads[v] == 0) return false;
    std::array<int,MAX_VALS> tier{}, end{}, cell{};
    for (int u = 0; u < t.nV; ++u) {
        tier[u] = ADDR_COST[t.phys_addr[u]];
        end[u] = std::max(t.last_read[u],t.birth[u]+1);
    }
    int weight = 0;
    for (int u = 0; u < t.nV; ++u) {
        if (tier[u] != 1 || t.birth[u] >= end[v] || t.birth[v] >= end[u]) continue;
        tier[u] = target;
        weight += t.nreads[u];
    }
    if (weight > t.nreads[v]) return false;
    tier[v] = 1;
    int free_after[64]{};
    for (int u = 0; u < t.nV; ++u) {
        const int low = (tier[u]-1)*(tier[u]-1)+1;
        const int high = std::min(MAX_ADDR,tier[u]*tier[u]);
        auto* next = std::find_if(free_after+low,free_after+high+1,
                                 [&](int finish){ return finish <= t.birth[u]; });
        if (next == free_after+high+1) return false;
        *next = end[u];
        cell[u] = next-free_after;
    }
    out = p;
    for (int u = 0; u < 32; ++u) out.in_addr[u] = cell[u];
    for (int i = 0; i < p.n_ops; ++i) {
        out.ops[i].dst = cell[32+i];
        out.ops[i].s1 = cell[t.op_s1_ssa[i]];
        if (t.op_s2_ssa[i] >= 0) out.ops[i].s2 = cell[t.op_s2_ssa[i]];
    }
    for (int i = 0; i < 16; ++i) out.out_addr[i] = cell[t.out_ssa[i]];
    return true;
}

bool replay(const ConcreteProg& base, const TraceInfo& t, const int* order,
            int tag_a, int tag_b, int preference, Rng& rng, ConcreteProg& dst) {
    int at[MAX_VALS];
    std::fill(at, at + 32, -1);
    for (int i = 0; i < base.n_ops; ++i) at[32 + order[i]] = i;
    std::vector<SsaNode> nodes;
    nodes.reserve(base.n_ops);
    for (int i = 0; i < base.n_ops; ++i) {
        const int old = order[i];
        const auto op = base.ops[old];
        auto route = [&](int v) {
            if (v < 0) return -1;
            const int tag = t.sem_tag[v];
            if (tag != tag_a && tag != tag_b) return at[v] < i ? v : -2;
            if (at[v] < i && preference == 0) return v;
            int best = -2, rank = INF_COST;
            for (int u = 0; u < t.nV; ++u) {
                if (t.sem_tag[u] != tag || at[u] >= i) continue;
                int score = ADDR_COST[t.phys_addr[u]] * 16 + (u == v ? 0 : 2);
                if (preference == 2) score += rng.bounded(24);
                if (score < rank) {
                    best = u;
                    rank = score;
                }
            }
            return best;
        };
        const int a = route(t.op_s1_ssa[old]), b = route(t.op_s2_ssa[old]);
        if (a < 0 || b == -2) return false;
        nodes.push_back({op.kind, 32 + old, a, b, op.dst});
    }
    if (!realize_ssa_with_repair(base.in_addr, nodes, t.out_ssa, 49, rng, dst)) return false;
    if (tag_a >= 0 || tag_b >= 0) prune_dead_copies_concrete(dst, false);
    return true;
}

// Detach selected consumers from two captures and insert each packet at
// independently chosen gaps. Stable ordering preserves the rest of the trace.
void braid(const ConcreteProg& p, const TraceInfo& t, const Stage& a, const Stage& b,
           Rng& rng, int* order) {
    int destination[MAX_OPS], member[MAX_OPS]{};
    for (int i = 0; i < p.n_ops; ++i) destination[i] = 4*i + 2;
    const std::array<const Stage*, 2> group{&a, &b};
    const bool cross = rng.bounded(2);
    for (int g = 0; g < 2; ++g) {
        const Stage& stage = *group[g];
        const Stage& other = *group[1-g];
        const int pivot = cross ? other.copy : stage.copy;
        const int lead = std::clamp(pivot + rng.range(-5, 8), 0, p.n_ops-1);
        auto pick = [&](int i) {
            if (!member[i]) {
                member[i] = g+1;
                destination[i] = 4*lead + g;
            }
        };
        if (rng.bounded(3) == 0) pick(stage.copy);
        const unsigned subset = 1+rng.bounded((1u << stage.products.size())-1);
        for (unsigned k = 0; k < stage.products.size(); ++k) {
            if (!(subset & (1u<<k))) continue;
            const int i = stage.products[k];
            pick(i);
            if (rng.bounded(2))
                for (int j = i+1; j < std::min(p.n_ops,i+9); ++j)
                    if (p.ops[j].kind == OP_ADD &&
                        (t.op_s1_ssa[j] == 32+i || t.op_s2_ssa[j] == 32+i))
                        pick(j);
        }
    }
    std::iota(order, order+p.n_ops, 0);
    std::stable_sort(order, order+p.n_ops, [&](int i, int j) {
        return destination[i] < destination[j];
    });
}

// Interleave the two capture chains on their original sparse support.
// This exchanges product/merge timing without shifting unrelated operations.
void interleave(const ConcreteProg& p, const TraceInfo& t, const Stage& a,
                const Stage& b, Rng& rng, int* order) {
    std::array<std::vector<int>,2> chains;
    std::array<const Stage*,2> chosen{&a,&b};
    int group[MAX_OPS]{};
    for (int c=0; c<2; ++c) {
        auto add = [&](int i) {
            if (group[i]) return;
            chains[c].push_back(i);
            group[i]=c+1;
        };
        if (rng.bounded(2)) add(chosen[c]->copy);
        for (int i:chosen[c]->products) {
            add(i);
            if (!rng.bounded(2)) continue;
            for (int j=i+1; j<std::min(i+12,p.n_ops); ++j)
                if (p.ops[j].kind==OP_ADD &&
                    (t.op_s1_ssa[j]==32+i || t.op_s2_ssa[j]==32+i))
                    add(j);
        }
        std::sort(chains[c].begin(),chains[c].end());
    }
    unsigned idx[2]{};
    for (int i=0; i<p.n_ops; ++i) {
        if (!group[i]) {
            order[i]=i;
            continue;
        }
        const unsigned remaining0=chains[0].size()-idx[0];
        const unsigned remaining1=chains[1].size()-idx[1];
        const int c=rng.bounded(remaining0+remaining1)<remaining0 ? 0 : 1;
        order[i]=chains[c][idx[c]++];
    }
}

#ifndef STAGE_GRAPH_MAIN
#define STAGE_GRAPH_MAIN main
#endif
int STAGE_GRAPH_MAIN(int argc, char** argv) {
    if (argc < 6) return 2;
    const auto start = std::chrono::steady_clock::now();
    auto elapsed = [&] {return std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();};
    const double seconds = std::stod(argv[1]);
    const std::string prefix = argv[2];
    Rng rng(std::stoull(argv[3]));
    const unsigned cap = std::stoul(argv[4]);
    const bool zipper = std::getenv("INTERLEAVE") != nullptr;
    const unsigned pool_cap = std::getenv("POOL_CAP") ? std::stoul(std::getenv("POOL_CAP")) : 350;
    std::ofstream edges(prefix+".edges"), keys(prefix+".orders", std::ios::binary);
    // Each framed emission is independently scored again by the Python reader.
    std::ofstream archive(prefix+".irpack", std::ios::binary);
    std::deque<Vertex> vertices;
    std::unordered_map<std::string,unsigned> ids;
    std::unordered_set<std::string> boundary;
    std::vector<std::pair<unsigned,int>> agenda, stage_frontier, alternate_frontier;
    std::unordered_set<std::string> seen_stages, seen_exits;
    uint64_t legal=0, generated=0, revisit=0, alternates=0, crossings=0, emitted=0, scored=0;
    int best=665, root_best=INF_COST;
    unsigned roots=0;
    auto emit = [&](const ConcreteProg& p, int score, unsigned id, char type) {
        const std::string ir = emit_concrete_ir(p);
        if (score_4x4_exact(ir) != score) throw std::runtime_error("score mismatch");
        archive << ir.size() << ' ' << score << ' ' << id << ' ' << type << '\n' << ir;
        ++emitted;
    };
    auto remember = [&](const ConcreteProg& p, int score, unsigned parent, int source, char move) {
        ++legal;
        if (score > 669) return;
        TraceInfo t;
        if (!build_trace_info(p,t)) throw std::runtime_error("bad trace");
        const auto key = arithmetic_key(p,t);
        if (score < 665) {
            if (score < best && seen_exits.insert(key).second) {
                best = score;
                emit(p,score,parent,'X');
                std::ofstream(prefix+".exit.ir") << emit_concrete_ir(p);
                edges << "exit " << parent << ' ' << source << ' ' << move << ' ' << score << std::endl;
                archive.flush();
                std::cout << "exit " << score << " parent " << parent << " depth "
                          << vertices[parent].depth << std::endl;
            }
            return;
        }
        if (score > 665) {
            if (boundary.size() < pool_cap && !ids.contains(key) &&
                (move == 'S' || rng.bounded(64) == 0) && boundary.insert(key).second)
                emit(p,score,parent,'B');
            return;
        }
        const auto stage = occupancy(p,t);
        auto it = ids.find(key);
        if (it == ids.end()) {
            if (vertices.size() >= cap) return;
            const unsigned id = vertices.size();
            ids.emplace(key,id);
            vertices.emplace_back();
            auto& v = vertices.back();
            v.depth = move == 'R' ? 0 : vertices[parent].depth+1;
            v.programs[0] = p;
            v.stages[0] = stage;
            keys.write(key.data(),key.size());
            agenda.emplace_back(id,0);
            if (seen_stages.insert(capture_pattern(p,t)).second) stage_frontier.emplace_back(id,0);
            emit(p,score,id,'V');
            edges << parent << ' ' << source << ' ' << id << " 0 " << move << '\n';
        } else {
            const unsigned id = it->second;
            auto& v = vertices[id];
            if (v.count == 1 && stage != v.stages[0]) {
                v.count = 2;
                v.programs[1] = p;
                v.stages[1] = stage;
                ++alternates;
                agenda.emplace_back(id,1);
                alternate_frontier.emplace_back(id,1);
                if (seen_stages.insert(capture_pattern(p,t)).second) stage_frontier.emplace_back(id,1);
                emit(p,score,id,'A');
                edges << parent << ' ' << source << ' ' << id << " 1 " << move << '\n';
            } else if (id != parent && (++revisit % 64) == 0) {
                for (unsigned r=0;r<v.count;++r) {
                    if (stage != v.stages[r]) continue;
                    edges << parent << ' ' << source << ' ' << id << ' ' << r << " C\n";
                    ++crossings;
                    break;
                }
            }
        }
    };
    const auto root = parse_concrete_ir(read_text_file(argv[5]));
    if (eval_and_verify_classical(root) != 665) return 3;
    remember(root,665,0,0,'R');
    ++roots;
    TraceInfo rt;
    if (!build_trace_info(root,rt)) return 4;
    int order[MAX_OPS];
    for (int i=0;i<root.n_ops;++i) for(int j=0;j<root.n_ops;++j) {
        if(i==j) continue;
        std::iota(order,order+root.n_ops,0);
        if(i<j) std::rotate(order+i,order+i+1,order+j+1);
        else std::rotate(order+j,order+i,order+i+1);
        ConcreteProg next;
        if (!replay(root,rt,order,-1,-1,0,rng,next)) continue;
        int cost = eval_and_verify_classical(next);
        if(cost>=INF_COST) continue;
        if(cost>665 && cost<=685) cost=ssa_tier_repack_concrete(next,cost);
        root_best=std::min(root_best,cost);
        remember(next,cost,0,0,'S');
    }
    std::cout << "root legal=" << legal-1 << " min=" << root_best << " vertices=" << vertices.size() << std::endl;
    for (int i=6;i<argc;++i) {
        const auto p = parse_concrete_ir(read_text_file(argv[i]));
        if (eval_and_verify_classical(p) != 665) return 5;
        remember(p,665,vertices.size(),0,'R');
        ++roots;
    }
    uint64_t braided=0, alternate_trials=0, exchanges=0;
    size_t cursor=0;
    for (unsigned batch=0; elapsed()<seconds && best==665; ++batch) {
        auto [id,slot] = batch%7==0 && cursor<agenda.size() ? agenda[cursor++] :
                         batch%5==0 && !alternate_frontier.empty() ?
                         alternate_frontier[rng.bounded(alternate_frontier.size())] :
                         batch%3==0 && !stage_frontier.empty() ?
                         stage_frontier[rng.bounded(stage_frontier.size())] :
                         agenda[rng.bounded(agenda.size())];
        const auto& p = vertices[id].programs[slot];
        TraceInfo t;
        if (!build_trace_info(p,t)) return 6;
        const auto cuts = stages(p,t);
        const auto passes = ++vertices[id].attempts[slot];
        if (!slot && passes == 1 && vertices[id].count == 1) {
            for (int v = 0; v < t.nV && best == 665 && vertices[id].count == 1; ++v) {
                ConcreteProg next;
                if (!exchange_tier_one(p,t,v,next)) continue;
                const int cost = eval_and_verify_classical(next);
                if (cost >= INF_COST) continue;
                ++exchanges;
                remember(next,cost,id,slot,'E');
            }
        }
        for (unsigned trial=0; trial<64 && best==665; ++trial) {
            ++generated;
            if (slot) ++alternate_trials;
            ConcreteProg next = p;
            char move = 'N';
            if (cuts.size() >= 2 && trial%4 != 0) {
                ++braided;
                move = 'P';
                const auto a = rng.bounded(cuts.size());
                auto b = rng.bounded(cuts.size()-1);
                if (b>=a) ++b;
                if (std::abs(cuts[a].copy-cuts[b].copy)>32 && trial%5!=0) continue;
                if (zipper) {
                    interleave(p,t,cuts[a],cuts[b],rng,order);
                    move='I';
                } else {
                    braid(p,t,cuts[a],cuts[b],rng,order);
                }
                if (!replay(p,t,order,cuts[a].tag,cuts[b].tag,trial%3,rng,next)) continue;
            } else {
                bool coupled=false;
                if (!propose(next,t,rng,10+rng.bounded(7),coupled)) continue;
            }
            int score=eval_and_verify_classical(next);
            if (score>=INF_COST) continue;
            ++scored;
            if (score>665 && score<= (passes<3 ? 678 : 671)) score=ssa_tier_repack_concrete(next,score);
            remember(next,score,id,slot,move);
        }
        if (batch%8000==0) {
            archive.flush(); edges.flush(); keys.flush();
            std::cout << "progress sec=" << elapsed() << " vertices=" << vertices.size()
                      << " alternate=" << alternates << " generated=" << generated
                      << " scored=" << scored << " archive=" << emitted << std::endl;
        }
    }
    std::cout << "final roots=" << roots << " vertices=" << vertices.size() << " alternate=" << alternates
              << " stage_patterns=" << seen_stages.size() << " generated=" << generated
              << " braided=" << braided << " exchanges=" << exchanges << " alternate_trials=" << alternate_trials << " scored=" << scored
              << " revisits=" << revisit << " sampled_edges=" << crossings << " archive=" << emitted
              << " best=" << best << " seconds=" << elapsed() << std::endl;
    return 0;
}
