#include <functional>
#define main native_search_main
#include "../../attempt_0055_ub_temper_restart_certified_666/work/search.cpp"
#undef main

using Tag = uint16_t;
using Mask = uint64_t;
using Memory = std::array<Tag, 64>;

struct TaskOp {
    Tag lhs, rhs, result;
    uint8_t kind, home;
};

std::string order_key(const ConcreteProg& p, const TraceInfo& trace) {
    std::string key;
    for (int i = 0; i < p.n_ops; ++i) {
        if (p.ops[i].kind == OP_COPY) continue;
        Tag tag = trace.sem_tag[32 + i];
        key.append(reinterpret_cast<const char*>(&tag), sizeof tag);
    }
    return key;
}

struct Seam {
    const ConcreteProg& parent;
    int left, width, budget = 0;
    Mask flexible = 0;
    bool free_outputs;
    std::array<bool, MAX_TAGS> exit_tag{};
    std::vector<Tag> capture_tags;
    std::vector<TaskOp> ops;
    Memory mem{}, required{};
    std::array<Mask, MAX_TAGS> replicas{}, demand{}, writers{}, producers{};
    Mask homes = 0, boundary = 0, mutable_boundary = 0;
    std::array<Mask,8> equivalent{};
    std::array<Mask,8> cheap{};
    std::array<PhysOp, 60> path{};
    std::unordered_map<std::string, int> memo;
    long nodes = 0, cap, leaves = 0;
    bool strict, aborted = false;
    std::function<bool(const ConcreteProg&, int)> emit;

    Seam(const ConcreteProg& p, const TraceInfo& t, int l, int w, int spare,
         long limit, bool improve_only, int mode,
         std::function<bool(const ConcreteProg&, int)> visit)
        : parent(p), left(l), width(w), free_outputs(l+w == p.n_ops), cap(limit),
          strict(improve_only), emit(std::move(visit)) {
        for (int v = 0; v < t.nV; ++v) {
            int a = t.phys_addr[v];
            if (t.birth[v] <= l) mem[a] = t.sem_tag[v];
        }
        for (int a = 1; a <= MAX_ADDR; ++a)
            if (mem[a]) replicas[mem[a]] |= Mask{1} << a;
        int right = l + w;
        for (int v = 0; v < t.nV; ++v) {
            if (!free_outputs && t.birth[v] <= right && t.last_read[v] > right) {
                int a = t.phys_addr[v];
                required[a] = t.sem_tag[v];
                boundary |= Mask{1} << a;
            }
        }
        if (free_outputs) {
            for (int c = 0; c < 16; ++c) {
                exit_tag[tag_subsum(c,15)] = true;
                budget += ADDR_COST[p.out_addr[c]];
            }
        }
        for (int i = l; i < right; ++i) {
            auto op = p.ops[i];
            Tag x = t.sem_tag[t.op_s1_ssa[i]];
            Tag y = op.s2 ? t.sem_tag[t.op_s2_ssa[i]] : 0;
            Tag z = t.sem_tag[32 + i];
            Mask bit = Mask{1} << (i-l);
            ops.push_back({x,y,z,op.kind,op.dst});
            homes |= Mask{1} << op.dst;
            if (mode && op.kind == OP_COPY &&
                (mode == 2 || (x >= 29 && x <= 32) || (x <= 16 && x % 4 == 0)))
                flexible |= bit;
            else demand[x] |= bit;
            if (y) demand[y] |= bit;
            writers[z] |= bit;
            if (op.kind != OP_COPY) producers[z] |= bit;
            budget += ADDR_COST[op.s1] + ADDR_COST[op.s2];
        }
        for (int a = 1; a <= MAX_ADDR && spare; ++a) {
            if ((homes | boundary) & (Mask{1} << a)) continue;
            homes |= Mask{1} << a;
            --spare;
        }
        mutable_boundary = homes & boundary;
        for (int a = 1; a <= MAX_ADDR; ++a) {
            Mask bit = Mask{1} << a;
            int tier = ADDR_COST[a];
            if ((homes & bit) && !(boundary & bit)) equivalent[tier-1] |= bit;
            cheap[tier-1] |= bit;
        }
        for (int i = 1; i < 8; ++i) cheap[i] |= cheap[i-1];
        if (flexible) {
            std::array<bool, MAX_TAGS> available{};
            for (const auto& op : ops) {
                available[op.lhs] = true;
                if (op.rhs) available[op.rhs] = true;
            }
            for (Tag tag : required) if (tag) available[tag] = true;
            for (int c = 0; c < 16; ++c)
                if (free_outputs) available[tag_subsum(c,15)] = true;
            for (Tag tag = 1; tag < MAX_TAGS; ++tag) {
                if (!available[tag] || (!is_input_tag(tag) && mode != 2)) continue;
                capture_tags.push_back(tag);
                writers[tag] |= flexible;
            }
        }
        budget -= strict;
    }

    void store(int a, Tag old, Tag value) {
        Mask bit = Mask{1} << a;
        replicas[old] &= ~bit;
        replicas[value] |= bit;
        mem[a] = value;
    }

    bool visit(Mask remaining, int cost, int step) {
        if (++nodes > cap) {
            aborted = true;
            return true;
        }

        // Missing boundary values need a future writer, and a missing live
        // semantic value must have an arithmetic producer. A copy cannot
        // recreate a value after its last replica disappears.
        for (Mask slots = mutable_boundary; slots; slots &= slots-1) {
            int a = std::countr_zero(slots);
            Tag wanted = required[a];
            if (wanted != mem[a] &&
                (!(writers[wanted] & remaining) ||
                 (!replicas[wanted] && !(producers[wanted] & remaining)))) return false;
        }
        if (!remaining) {
            ++leaves;
            ConcreteProg child = parent;
            int i = left;
            for (int j = 0; j < width; ++j)
                if (path[j].dst) child.ops[i++] = path[j];
            std::copy(parent.ops+left+width, parent.ops+parent.n_ops, child.ops+i);
            child.n_ops -= left+width-i;
            if (free_outputs) {
                for (int c = 0; c < 16; ++c) {
                    Mask locations = replicas[tag_subsum(c,15)];
                    if (!locations) return false;
                    int addr = std::countr_zero(locations);
                    child.out_addr[c] = addr;
                    cost += ADDR_COST[addr];
                }
                if (cost > budget) return false;
            }
            return emit(child, budget + strict - cost);
        }

        int bound = cost;
        const int cheapest = ADDR_COST[std::countr_zero(homes)];
        std::array<uint8_t,60> forced{};
        for (Mask slots = mutable_boundary; slots; slots &= slots-1) {
            int a = std::countr_zero(slots);
            Tag wanted = required[a];
            Mask future = writers[wanted] & remaining;
            if (mem[a] != wanted && std::has_single_bit(future)) {
                int i = std::countr_zero(future);
                if (forced[i] && forced[i] != a) return false;
                forced[i] = a;
            }
        }
        auto lower = [&](Tag tag) {
            int resident = replicas[tag] ? ADDR_COST[std::countr_zero(replicas[tag])] : 1000;
            if (resident == 1000 && !(producers[tag] & remaining)) return resident;
            Mask future = writers[tag] & remaining;
            if (!future) return resident;
            if (std::has_single_bit(future) && forced[std::countr_zero(future)])
                return std::min(resident,int(ADDR_COST[forced[std::countr_zero(future)]]));
            return std::min(cheapest, resident);
        };
        for (Mask todo = remaining; todo; todo &= todo-1) {
            if (flexible & (todo & -todo)) continue;
            auto op = ops[std::countr_zero(todo)];
            bound += lower(op.lhs) + (op.rhs ? lower(op.rhs) : 0);
        }
        if (free_outputs) {
            int exit_bound = 16;
            for (int tier = 0; tier < 7; ++tier) {
                Mask affordable = cheap[tier];
                int fixed = 0, fixed_inside = 0, movable_outside = 0, movable = 0;
                for (int c = 0; c < 16; ++c) {
                    Tag wanted = tag_subsum(c,15);
                    Mask low = replicas[wanted] & affordable;
                    if ((writers[wanted] & remaining) &&
                        (replicas[wanted] || (producers[wanted] & remaining))) {
                        if (low & ~homes) ++movable_outside;
                        else ++movable;
                    } else {
                        if (!replicas[wanted]) return false;
                        if (low) {
                            ++fixed;
                            fixed_inside += !(low & ~homes);
                        }
                    }
                }
                int available = std::popcount(affordable & homes) - fixed_inside;
                exit_bound += 16 - fixed - movable_outside - std::min(movable,available);
            }
            bound += exit_bound;
        }
        if (bound > budget) return false;

        // At equal prefix costs the state has the same possible exits.
        // For graph growth retain equal-cost alternatives near the end.
        std::string key;
        key.append(reinterpret_cast<const char*>(&remaining), sizeof remaining);
        auto key_value = [&](int a) {
            Tag value = mem[a];
            if (!(demand[value] & remaining) && value != required[a] && !exit_tag[value] &&
                !(writers[value] & remaining)) return Tag{0};
            return value;
        };
        auto append = [&](Tag v) {
            key.append(reinterpret_cast<const char*>(&v),sizeof v);
        };
        for (Mask slots = mutable_boundary; slots; slots &= slots-1)
            append(key_value(std::countr_zero(slots)));
        for (Mask slots : equivalent) {
            std::array<Tag,15> values{};
            int n = 0;
            for (; slots; slots &= slots-1) values[n++] = key_value(std::countr_zero(slots));
            std::sort(values.begin(),values.begin()+n);
            for (int i = 0; i < n; ++i) append(values[i]);
        }
        auto [it, fresh] = memo.try_emplace(std::move(key), cost);
        if (!fresh) {
            if (it->second < cost || (it->second == cost && (strict || step < width-3))) return false;
            it->second = cost;
        }

        for (Mask todo = remaining; todo; todo &= todo-1) {
            int i = std::countr_zero(todo);
            TaskOp op = ops[i];
            Mask rest = remaining ^ (Mask{1} << i);
            bool flex = bool(flexible & (Mask{1} << i));
            if (flex && !forced[i]) {
                // A zero destination marks a dropped capture in the replay.
                // Only branch once on dropping any currently unassigned copy.
                if ((remaining & flexible & ((Mask{1} << i)-1)) == 0) {
                    path[step] = {};
                    if (visit(rest,cost,step+1)) return true;
                }
            }
            auto place = [&](TaskOp op) {
                if (!replicas[op.lhs] || (op.rhs && !replicas[op.rhs])) return false;
                int a = std::countr_zero(replicas[op.lhs]);
                int b = op.rhs ? std::countr_zero(replicas[op.rhs]) : 0;
                int next_cost = cost + ADDR_COST[a] + ADDR_COST[b];
                if (next_cost > budget) return false;
                if (forced[i] && op.result != required[forced[i]]) return false;
                Mask choices = forced[i] ? (Mask{1} << forced[i]) : homes;
                Mask seen_addresses = 0;
                while (choices) {
                    int dst = (choices & (Mask{1} << op.home)) ? op.home : std::countr_zero(choices);
                    Mask bit = Mask{1} << dst;
                    choices ^= bit;
                    Tag old = mem[dst];
                    bool equivalent_choice = false;
                    if (!(boundary & bit)) {
                        Mask peers = seen_addresses & equivalent[ADDR_COST[dst]-1];
                        for (; peers; peers &= peers-1)
                            if (key_value(std::countr_zero(peers)) == key_value(dst)) {
                                equivalent_choice = true;
                                break;
                            }
                        seen_addresses |= bit;
                    }
                    if (equivalent_choice) continue;
                    if (flex && old == op.result) continue;
                    if (old != op.result && old && replicas[old] == bit &&
                        ((demand[old] & rest) || exit_tag[old]) && !(producers[old] & rest)) continue;
                    if (required[dst] && required[dst] != op.result &&
                        !(writers[required[dst]] & rest)) continue;
                    path[step] = {op.kind, uint8_t(dst), uint8_t(a), uint8_t(b)};
                    if (old != op.result) store(dst, old, op.result);
                    bool stop = visit(rest, next_cost, step+1);
                    if (old != op.result) store(dst, op.result, old);
                    if (stop) return true;
                }
                return false;
            };
            if (place(op)) return true;
            if (flex) {
                for (Tag tag : capture_tags)
                    if (tag != op.result && place({tag,0,tag,OP_COPY,op.home})) return true;
            }
        }
        return false;
    }

    void run() { visit((Mask{1} << width)-1, 0, 0); }
};

struct Vertex {
    ConcreteProg program;
    int depth;
    size_t parent;
};

#ifndef APERTURE_LIBRARY
int main(int argc, char** argv) {
    if (argc != 10) return 2;
    auto root = parse_concrete_ir(read_text_file(argv[1]));
    int base = eval_and_verify_classical(root);
    if (base == INF_COST) return 3;
    std::string prefix = argv[2];
    Rng rng(std::stoull(argv[3]));
    int max_width = std::stoi(argv[4]);
    int extras = std::stoi(argv[5]);
    long cap = std::stol(argv[6]);
    double seconds = std::stod(argv[7]);
    int max_vertices = std::stoi(argv[8]);
    int mode = std::stoi(argv[9]);
    if (max_width < 2 || max_width > 60 || max_vertices < 1) return 4;
    auto start = std::chrono::steady_clock::now();
    auto elapsed = [&] {
        return std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    };
    std::ofstream archive(prefix+".irs"), edges(prefix+".edges");
    double next_status = 1;
    std::vector<Vertex> graph;
    std::unordered_map<std::string, size_t> ids;
    std::unordered_set<Mask> observed_edges;
    long seams = 0, cutoffs = 0, nodes = 0, leaves = 0, strict_seams = 0, strict_cutoffs = 0;
    int best = base, max_depth = 0;
    bool in_direct = true;

    auto add = [&](const ConcreteProg& q, size_t parent, int left, int w, int gain) {
        if (!gain && graph.size() >= size_t(max_vertices)) return false;
        TraceInfo t{};
        if (!build_trace_info(q,t)) throw std::runtime_error("invalid boundary replay");
        int score = eval_and_verify_classical(q);
        if (score != base-gain) throw std::runtime_error("incorrect seam cost delta");
        auto key = order_key(q,t);
        auto [it, fresh] = ids.try_emplace(key, graph.size());
        size_t id = it->second;
        int depth = graph.empty() ? 0 : graph[parent].depth+1;
        if (gain > 0) {
            best = score;
            archive << "EXIT " << parent << ' ' << score << ' ' << left << ' ' << w
                    << '\n' << emit_concrete_ir(q) << "\nEND\n" << std::flush;
            std::ofstream(prefix+".best.ir") << emit_concrete_ir(q) << '\n';
            std::cout << "EXIT score=" << score << " parent=" << parent << " depth=" << depth
                      << " left=" << left << " width=" << w << " direct=" << in_direct << std::endl;
            return true;
        }
        if (fresh) {
            archive << id << ' ' << score << ' ' << parent << ' ' << depth << ' ' << left << ' ' << w
                    << '\n' << emit_concrete_ir(q) << "\nEND\n";
            if (id == 1) archive.flush();
            graph.push_back({q,depth,parent});
            max_depth = std::max(max_depth,depth);
        }
        bool same_layout = fresh || (graph[id].program.n_ops == q.n_ops &&
            std::memcmp(graph[id].program.ops,q.ops,q.n_ops*sizeof(PhysOp)) == 0 &&
            std::memcmp(graph[id].program.out_addr,q.out_addr,16) == 0);
        if (same_layout && id != parent && observed_edges.insert((Mask(parent) << 32) | id).second)
            edges << parent << ' ' << id << ' ' << left << ' ' << w << '\n';
        return false;
    };
    add(root,0,0,0,0);

    auto status = [&](const char* label) {
        std::cout << label << " time=" << elapsed() << " vertices=" << graph.size() << " edges="
                  << observed_edges.size() << " depth=" << max_depth << " seams=" << seams
                  << " cutoffs=" << cutoffs << " strict_seams=" << strict_seams
                  << " strict_cutoffs=" << strict_cutoffs << " nodes=" << nodes
                  << " leaves=" << leaves << " best=" << best << std::endl;
        archive.flush();
        edges.flush();
    };

    auto expand = [&](size_t parent, int left, int width, bool strict, long local_cap, int local_mode) {
        ConcreteProg p = graph[parent].program;
        TraceInfo t{};
        build_trace_info(p,t);
        Seam seam(p,t,left,width,extras,local_cap,strict,local_mode,[&](const ConcreteProg& child,int gain) {
            return add(child,parent,left,width,gain);
        });
        seam.run();
        ++seams;
        cutoffs += seam.aborted;
        strict_seams += strict;
        strict_cutoffs += strict && seam.aborted;
        nodes += seam.nodes;
        leaves += seam.leaves;
    };

    // Every shorter window is contained in at least one width-max_width
    // window. Scan shorter windows too, as they may have different home sets.
    for (int width = 2; width <= max_width && best == base; ++width)
        expand(0,root.n_ops-width,width,true,cap,mode);
    status("DIRECT_TAIL");
    for (int width = 2; width <= std::min(12,max_width) && best == base; ++width) {
        for (int l = 0; l+width <= root.n_ops && best == base; ++l)
            expand(0,l,width,true,cap, mode);
        status("DIRECT");
        if (elapsed() > seconds * 0.65) break;
    }
    in_direct = false;
    for (int width = 2; width <= std::min(max_width,6) && best == base; ++width) {
        for (int l = 0; l+width <= root.n_ops && best == base; ++l)
            expand(0,l,width,false,std::min(10000L,cap), 0);
    }
    status("FIRST");
    size_t iteration = 0;
    std::unordered_set<Mask> expanded;
    while (graph.size() > 1 && elapsed() < seconds && best == base) {
        size_t parent = 1 + rng.bounded(graph.size()-1);
        int width = rng.range(std::max(2,max_width-9),max_width);
        int left = rng.bounded(graph[parent].program.n_ops-width+1);
        if (iteration % 2 == 0) {
            int seam_center = rng.range(79,106);
            left = std::clamp(seam_center-width/2,0,graph[parent].program.n_ops-width);
        }
        if (iteration % 3 != 0) left = graph[parent].program.n_ops-width;
        bool strict = iteration % 3 != 0 || graph.size() >= size_t(max_vertices);
        ++iteration;
        Mask code = (Mask(parent) << 24) | (Mask(left) << 10) | (Mask(width) << 2) | strict;
        if (!expanded.insert(code).second) {
            if (iteration % 10000 == 0 && expanded.size() >= max_vertices * 500L) break;
            continue;
        }
        expand(parent,left,width,strict,cap,mode);
        if (elapsed() >= next_status) {
            status("GRAPH");
            next_status = elapsed() + 5;
        }
    }
    status("DONE");
}

#endif
