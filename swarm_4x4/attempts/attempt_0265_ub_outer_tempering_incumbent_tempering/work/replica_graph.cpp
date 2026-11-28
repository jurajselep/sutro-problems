#define STAGE_GRAPH_MAIN prior_graph_main
#include "../../attempt_0183_ub_outer_tempering_incumbent_tempering/work/stage_graph.cpp"
#undef STAGE_GRAPH_MAIN
#include <bit>
#include <random>
#include <set>

struct Cut {
    int first, width, tag_a, tag_b;
    auto operator<=>(const Cut&) const = default;
};

struct ReplicaWindow {
    const ConcreteProg& root;
    const TraceInfo& trace;
    Cut cut;
    int mode, cap, offset, goal = 0, best, suffix_floor = 0;
    uint32_t all, producers[2]{}, depends[30]{}, uses[MAX_VALS]{};
    int ssa[30][2]{}, group[30][2]{}, output_group[30]{};
    int pinned[MAX_VALS]{}, cell[MAX_VALS]{};
    uint64_t tiers[8]{}, reserved = 0;
    ConcreteProg current, winner, tied;
    bool has_tie = false, tie_switched = false, winner_switched = false;
    int visits = 0;
    bool require_switch;
    std::string root_order;
    std::unordered_map<std::string, int> memo;

    int owner_group(int v) const {
        return trace.sem_tag[v] == cut.tag_a ? 0 : trace.sem_tag[v] == cut.tag_b ? 1 : -1;
    }

    ReplicaWindow(const ConcreteProg& p, const TraceInfo& t, Cut c, int m, int budget)
        : root(p), trace(t), cut(c), mode(m), cap(budget), offset(32+c.first),
          all((1u<<c.width)-1), current(p), winner(p), tied(p), require_switch(std::getenv("SWITCH_ONLY") != nullptr),
          root_order(arithmetic_key(p,t)) {
        if (mode == 5 || mode == 6) {
            TraceInfo original;
            if (!build_trace_info(p,original)) throw std::runtime_error("invalid original");
            root_order = arithmetic_key(p,original);
        }
        int resident[64]{};
        for (int v = 0; v < offset; ++v) resident[t.phys_addr[v]] = v+1;
        for (int j = 0; j < c.width; ++j) {
            int i = c.first+j;
            output_group[j] = owner_group(offset+j);
            if (output_group[j] >= 0) producers[output_group[j]] |= 1u<<j;
            ssa[j][0] = t.op_s1_ssa[i];
            ssa[j][1] = t.op_s2_ssa[i];
            for (int slot = 0; slot < 2; ++slot) {
                int s = ssa[j][slot];
                group[j][slot] = s < 0 ? -1 : owner_group(s);
                if (s < 0) continue;
                goal += ADDR_COST[t.phys_addr[s]];
                if (group[j][slot] >= 0) continue;
                uses[s] |= 1u<<j;
                if (s >= offset) depends[j] |= 1u<<(s-offset);
            }
        }
        uint64_t busy = 0;
        std::array<uint64_t, 2> replicas{};
        for (int v = 0; v < offset+c.width; ++v) {
            int a = t.phys_addr[v];
            if (t.last_read[v] > c.first+c.width && (mode < 7 || owner_group(v) < 0)) {
                pinned[v] = a;
                reserved |= 1ULL<<a;
            }
            if (v >= offset) continue;
            cell[v] = a;
            if (uses[v] || pinned[v]) busy |= 1ULL<<a;
            if (resident[a] != v+1) continue;
            int g = owner_group(v);
            if (g >= 0) replicas[g] |= 1ULL<<a;
        }
        for (int a = 1; a <= 49; ++a) tiers[ADDR_COST[a]] |= 1ULL<<a;
        if (mode >= 7) {
            std::array<uint64_t,2> optimistic{~1ULL,~1ULL};
            bool switched = false;
            suffix_floor = suffix_cost(optimistic,switched,false);
            for (int i = c.first+c.width; i < root.n_ops; ++i) {
                for (int s : {t.op_s1_ssa[i],t.op_s2_ssa[i]}) {
                    if (s >= 0 && owner_group(s) >= 0) goal += ADDR_COST[t.phys_addr[s]];
                }
            }
        }
        best = goal+1;
        visit(all, busy, replicas, 0, false);
    }

    int suffix_cost(std::array<uint64_t,2> replicas, bool& switched, bool rewrite) {
        int cost = 0;
        for (int i = cut.first+cut.width; i < root.n_ops; ++i) {
            auto op = root.ops[i];
            for (int slot : {0,1}) {
                int s = slot ? trace.op_s2_ssa[i] : trace.op_s1_ssa[i];
                int g = s < 0 ? -1 : owner_group(s);
                if (g < 0) continue;
                if (!replicas[g]) return 1000;
                int a = std::countr_zero(replicas[g]);
                uint8_t& original_addr = slot ? op.s2 : op.s1;
                switched |= a != original_addr;
                original_addr = a;
                cost += ADDR_COST[a];
            }
            if (rewrite) current.ops[i] = op;
            auto written = 1ULL<<op.dst;
            replicas[0] &= ~written;
            replicas[1] &= ~written;
            int group = owner_group(32+i);
            if (group >= 0) replicas[group] |= written;
        }
        return cost;
    }

    ConcreteProg compact() const {
        ConcreteProg result = current;
        int keep = cut.first;
        for (int i = cut.first; i < root.n_ops; ++i) {
            if (current.ops[i].dst != 0) result.ops[keep++] = current.ops[i];
        }
        result.n_ops = keep;
        return result;
    }

    bool erasable(int j) const {
        return (mode == 3 || mode == 4 || mode == 9) && output_group[j] >= 0 && !pinned[offset+j];
    }

    void visit(uint32_t todo, uint64_t busy, std::array<uint64_t,2> replicas, int paid, bool switched) {
        if (visits >= cap) return;
        if (!todo) {
            if (mode >= 7) paid += suffix_cost(replicas,switched,true);
            if (paid < goal && paid < best) {
                best = paid;
                winner = compact();
                winner_switched = switched;
            } else if (paid == goal && (!require_switch || switched) && (!has_tie || (switched && !tie_switched))) {
                auto candidate = compact();
                TraceInfo checked;
                if (!build_trace_info(candidate, checked)) throw std::runtime_error("invalid tie");
                if (arithmetic_key(candidate,checked) != root_order) {
                    has_tie = true;
                    tied = candidate;
                    tie_switched = switched;
                }
            }
            return;
        }

        int cheapest[2]{}, min_tier[2]{};
        for (int g = 0; g < 2; ++g) {
            if (replicas[g]) cheapest[g] = std::countr_zero(replicas[g]);
            min_tier[g] = producers[g]&todo ? 1 : cheapest[g] ? ADDR_COST[cheapest[g]] : 1000;
        }
        int bound = paid + suffix_floor;
        for (uint32_t ops = todo; ops; ops &= ops-1) {
            int j = std::countr_zero(ops), read_tier[2]{};
            if (erasable(j)) continue;
            for (int slot = 0; slot < 2; ++slot) {
                int s = ssa[j][slot], g = group[j][slot];
                if (s < 0) continue;
                if (g >= 0) read_tier[slot] = min_tier[g];
                else if (pinned[s]) read_tier[slot] = ADDR_COST[pinned[s]];
                else if (s >= offset && (todo&(1u<<(s-offset)))) read_tier[slot] = 1;
                else read_tier[slot] = ADDR_COST[cell[s]];
            }
            bound += read_tier[0] + read_tier[1];
            if (read_tier[0] == 1 && read_tier[1] == 1 && trace.sem_tag[ssa[j][0]] != trace.sem_tag[ssa[j][1]]) ++bound;
            if (bound >= best || bound > goal) return;
        }
        std::string key;
        key.append(reinterpret_cast<const char*>(&todo), sizeof(todo));
        key.append(reinterpret_cast<const char*>(replicas.data()), sizeof(replicas));
        key.push_back(switched);
        for (int j = 0; j < cut.width; ++j) {
            int v = offset+j;
            key.push_back(char(!(todo&(1u<<j)) && (uses[v]&todo) ? cell[v] : 0));
        }
        auto [it, fresh] = memo.try_emplace(std::move(key), paid);
        if (!fresh) {
            if (it->second <= paid) return;
            it->second = paid;
        }
        ++visits;

        for (uint32_t ops = todo; ops && visits < cap; ops &= ops-1) {
            int j = std::countr_zero(ops), v = offset+j;
            if (depends[j]&todo) continue;
            uint32_t after = todo^(1u<<j);
            int slot_index = cut.first+cut.width-std::popcount(todo);
            if (erasable(j)) {
                current.ops[slot_index] = {};
                visit(after,busy,replicas,paid,switched);
            }
            uint64_t next_busy = busy;
            int spent = paid, addr[2]{};
            bool changed_route = switched, ready = true;
            for (int slot = 0; slot < 2; ++slot) {
                int s = ssa[j][slot], g = group[j][slot];
                if (s < 0) continue;
                if (g >= 0) {
                    addr[slot] = cheapest[g];
                    if (!addr[slot]) { ready = false; break; }
                    changed_route |= (s >= offset && (todo&(1u<<(s-offset)))) || addr[slot] != cell[s];
                } else {
                    addr[slot] = cell[s];
                    if (!pinned[s] && !(uses[s]&after)) next_busy &= ~(1ULL<<addr[slot]);
                }
                spent += ADDR_COST[addr[slot]];
            }
            if (!ready || spent >= best || spent > goal) continue;
            int original = trace.phys_addr[v];
            uint64_t preferred = 1ULL<<original, choices = 0;
            if (pinned[v] || mode == 0 || mode == 3) {
                choices = preferred & ~next_busy;
            } else {
                // Occupied replicas are distinguished from vacant cells. Exterior
                // destinations remain distinct even when they have equal prices.
                uint64_t occupied = reserved | replicas[0] | replicas[1];
                choices = occupied & ~next_busy;
                for (int tier = 1; tier <= 7; ++tier) {
                    uint64_t free = tiers[tier] & ~(occupied | next_busy);
                    if (free) choices |= free & preferred ? preferred : free & -free;
                }
                if ((mode == 2 || mode == 4 || mode == 5 || mode == 7 || mode == 9) && output_group[j] < 0) choices &= tiers[ADDR_COST[original]];
            }
            while (choices && visits < cap) {
                int a = choices & preferred ? original : std::countr_zero(choices);
                uint64_t bit = 1ULL<<a;
                choices ^= bit;
                cell[v] = a;
                current.ops[slot_index] = {
                    root.ops[cut.first+j].kind, uint8_t(a), uint8_t(addr[0]), uint8_t(addr[1])};
                auto next_replicas = replicas;
                next_replicas[0] &= ~bit;
                next_replicas[1] &= ~bit;
                if (output_group[j] >= 0) next_replicas[output_group[j]] |= bit;
                uint64_t live = pinned[v] || (uses[v]&after) ? bit : 0;
                visit(after, next_busy|live, next_replicas, spent, changed_route);
            }
        }
    }
};

// Reassociate a two-add subtree. The internal result has exactly one read
// and the three inputs still have one read each within the window.
std::vector<TraceInfo> reassociations(const ConcreteProg& p, const TraceInfo& t, Cut cut) {
    std::vector<TraceInfo> variants;
    for (int outer = cut.first; outer < cut.first+cut.width; ++outer) {
        if (p.ops[outer].kind != OP_ADD) continue;
        for (int slot = 0; slot < 2; ++slot) {
            int inner_value = slot ? t.op_s2_ssa[outer] : t.op_s1_ssa[outer];
            int other = slot ? t.op_s1_ssa[outer] : t.op_s2_ssa[outer];
            int inner = inner_value-32;
            if (inner < cut.first || p.ops[inner].kind != OP_ADD || t.nreads[inner_value] != 1) continue;
            for (int take : {0,1}) {
                int combined = take ? t.op_s2_ssa[inner] : t.op_s1_ssa[inner];
                int remaining = take ? t.op_s1_ssa[inner] : t.op_s2_ssa[inner];
                TraceInfo variant = t;
                variant.op_s1_ssa[inner] = combined;
                variant.op_s2_ssa[inner] = other;
                variant.op_s1_ssa[outer] = inner_value;
                variant.op_s2_ssa[outer] = remaining;
                variant.sem_tag[inner_value] = tag_subsum(subsum_cell(t.sem_tag[combined]),
                    subsum_mask(t.sem_tag[combined])|subsum_mask(t.sem_tag[other]));
                variants.push_back(variant);
            }
        }
    }
    return variants;
}

struct GraphVertex {
    ConcreteProg program;
    int parent;
    int root;
};

int main(int argc, char** argv) {
    if (argc < 9) return 2;
    std::string prefix = argv[1];
    int seconds = std::stoi(argv[2]), cap = std::stoi(argv[3]), mode = std::stoi(argv[4]);
    int min_width = std::stoi(argv[5]), max_width = std::stoi(argv[6]), cut_limit = std::stoi(argv[7]);
    if (min_width < 2 || max_width > 30) return 2;
    auto start = std::chrono::steady_clock::now();
    std::ofstream pack(prefix+".irpack", std::ios::binary), edges(prefix+".edges");
    std::vector<GraphVertex> vertices;
    std::unordered_map<std::string,int> orders;
    std::set<std::string> scored_exits;
    int best = 665, exits = 0;
    auto emit = [&](const ConcreteProg& p, int value, int parent, const Cut& cut, char flag) {
        TraceInfo trace;
        if (!build_trace_info(p,trace) || eval_and_verify_classical(p)!=value)
            throw std::runtime_error("invalid graph witness");
        auto order = arithmetic_key(p,trace);
        int next = vertices.size();
        if (flag == 'X') {
            if (value < best) {
                const auto ir = emit_concrete_ir(p);
                if (score_4x4_exact(ir)!=value) throw std::runtime_error("exit score mismatch");
                best = value;
                std::ofstream(prefix+".exit.ir") << ir;
            }
            if (!scored_exits.insert(std::move(order)).second) return;
            next = -1-exits++;
        }
        else {
            auto [it, fresh] = orders.try_emplace(std::move(order), next);
            if (!fresh) next = it->second;
            edges << parent << ' ' << next << ' ' << cut.first << ' ' << cut.width
                  << ' ' << cut.tag_a << ' ' << cut.tag_b << ' ' << flag << '\n';
            if (!fresh) return;
            vertices.push_back({p,parent,parent < 0 ? next : vertices[parent].root});
        }
        const auto ir = emit_concrete_ir(p);
        if (score_4x4_exact(ir)!=value) throw std::runtime_error("score mismatch");
        pack << ir.size() << ' ' << value << ' ' << next << ' ' << flag << '\n' << ir;
        if (flag == 'X') {
            edges << parent << ' ' << next << ' ' << cut.first << ' ' << cut.width
                  << ' ' << cut.tag_a << ' ' << cut.tag_b << ' ' << flag << '\n';
        }
    };
    for (int i=8; i<argc; ++i) {
        std::ifstream file(argv[i],std::ios::binary);
        if (!file) return 4;
        std::string data((std::istreambuf_iterator<char>(file)), {});
        emit(parse_concrete_ir(data),665,-1,Cut{},'S');
    }
    std::cout << "seeds " << vertices.size() << std::endl;
    std::mt19937 rng(265);
    int nwindow = 0, capped = 0, expanded = 0, variants = 0;
    uint64_t states = 0;
    auto within_time = [&]() {
        return std::chrono::steady_clock::now() - start < std::chrono::seconds(seconds);
    };
    for (int idx = 0; idx < int(vertices.size()) && within_time(); ++idx) {
        auto p = vertices[idx].program;
        TraceInfo t;
        if (!build_trace_info(p,t)) return 3;
        auto captures = stages(p,t);
        std::set<Cut> cases;
        for (size_t i = 0; i < captures.size(); ++i) {
            for (size_t j = i+1; j < captures.size(); ++j) {
                auto a = captures[i], b = captures[j];
                if (b.copy - a.copy >= max_width) break;
                if (a.tag == b.tag) continue;
                for (int width = std::max(min_width,b.copy-a.copy+1); width <= max_width; ++width) {
                    for (int first = std::max(0,b.copy-width+1); first <= std::min(a.copy,p.n_ops-width); ++first) {
                        cases.insert({first,width,std::min(a.tag,b.tag),std::max(a.tag,b.tag)});
                    }
                }
            }
        }
        int before = nwindow, prior_cap = capped, prior_vertices = vertices.size();
        std::vector<Cut> cuts(cases.begin(), cases.end());
        if (idx || cut_limit) std::shuffle(cuts.begin(),cuts.end(),rng);
        for (auto cut : cuts) {
            if (!within_time() || (cut_limit && idx && nwindow-before >= cut_limit)) break;
            ++nwindow;
            auto process = [&](const TraceInfo& trace) {
                ReplicaWindow w(p,trace,cut,mode,cap);
                ++variants;
                capped += w.visits >= cap;
                states += w.visits;
                if (w.best < w.goal) {
                    emit(w.winner,665+w.best-w.goal,idx,cut,'X');
                    pack.flush();
                    edges.flush();
                    std::cout << "exit parent " << idx << " root " << vertices[idx].root
                              << " score " << 665+w.best-w.goal << " switched " << w.winner_switched << std::endl;
                    return true;
                }
                if (w.has_tie) emit(w.tied,665,idx,cut,w.tie_switched ? 'R' : 'V');
                return false;
            };
            bool found = false;
            if (mode != 5 && mode != 6) found = process(t);
            else {
                for (const auto& trace : reassociations(p,t,cut)) {
                    if (!within_time()) break;
                    found |= process(trace);
                    if (found) break;
                }
            }
            if (found && idx) break;
        }
        ++expanded;
        if (idx < 10 || idx % 20 == 0 || exits) {
            std::cout << "vertex " << idx << " root " << vertices[idx].root << " windows "
                      << nwindow-before << '/' << cuts.size() << " capped " << capped-prior_cap
                      << " new " << vertices.size()-prior_vertices << " states " << states << std::endl;
            pack.flush();
            edges.flush();
        }
        if (exits && idx) break;
    }
    std::cout << "final vertices " << vertices.size() << " expanded " << expanded
              << " windows " << nwindow << " variants " << variants << " capped " << capped << " states " << states
              << " exits " << exits << " best " << best << std::endl;
}
