#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
using U = uint64_t;
constexpr int tiers = 7;

struct Placement {
    U low{}, middle{}, high{};
    bool operator==(const Placement&) const = default;
    U on_tier(int t) const {
        return (t&1 ? low : ~low) & (t&2 ? middle : ~middle) & (t&4 ? high : ~high);
    }
    Placement retain(U mask) const { return {low&mask,middle&mask,high&mask}; }
    Placement put(int t,U bit) const {
        return {low | ((t&1) ? bit : 0),middle | ((t&2) ? bit : 0),high | ((t&4) ? bit : 0)};
    }
};
struct Key {
    U done;
    Placement placement;
    bool operator==(const Key&) const = default;
};
struct Hash {
    size_t operator()(const Key& key) const {
        return key.done * 0x9e3779b97f4a7c15ULL ^
               (key.placement.low * 0xbf58476d1ce4e5b9ULL) ^
               (key.placement.middle * 0x94d049bb133111ebULL) ^
               (key.placement.high * 0xd6e8feb86659fd93ULL);
    }
};
struct Value { U consumers; int birth, weight, home; bool outgoing; };
struct Constraint { U members; array<int,tiers+1> residual; };
struct Price { U members; int tier, capacity, price; };
struct Node {
    Key key;
    int spent, estimate, priced, penalty, parent, op, tier;
};
struct Cut {
    U changing;
    array<int,tiers+1> fixed{};
    int total_fixed{};
};

int main() {
    int m, n, incoming, exterior, beam, cutoff, salt;
    if (!(cin >> m >> n >> incoming >> exterior >> beam >> cutoff >> salt)) return 1;
    if (m > 55 || incoming+m > 63) return 2;
    const U full = (U(1)<<m)-1;
    const int steps = incoming + m;
    vector<U> dependency(m);
    for (auto& mask : dependency) cin >> mask;
    vector<Value> values(n);
    vector<int> variables(steps);
    for (int i=0; i<n; ++i) {
        int variable;
        auto& v = values[i];
        cin >> v.consumers >> v.birth >> v.weight >> v.home >> v.outgoing >> variable;
        if (variable >= 0) variables[variable] = i;
    }
    vector<Constraint> constraints(exterior);
    for (auto& c : constraints) {
        cin >> c.members;
        for (int t=1; t<=tiers; ++t) cin >> c.residual[t];
    }
    vector<vector<int>> checks(steps);
    vector<int> domain(steps, 254), least(steps);
    for (int i=0; i<steps; ++i) {
        for (int j=0; j<exterior; ++j) if ((constraints[j].members>>i)&1) {
            checks[i].push_back(j);
            for (int t=1; t<=tiers; ++t)
                if (constraints[j].residual[t] <= 0) domain[i] &= ~(1<<t);
        }
        if (!domain[i]) { cout << "empty domain\n"; return 0; }
        least[i] = countr_zero(unsigned(domain[i])) * values[variables[i]].weight;
    }
    int dual_floor;
    cin >> dual_floor;
    vector<array<int,tiers+1>> excess(steps);
    for (auto& row : excess)
        for (int t=1;t<=tiers;++t) cin >> row[t];
    int price_count;
    cin >> price_count;
    vector<Price> prices(price_count);
    vector<vector<int>> price_checks(steps);
    for (int j=0;j<price_count;++j) {
        auto& row=prices[j];
        cin >> row.members >> row.tier >> row.capacity >> row.price;
        U rest=row.members;
        while (rest) {
            int i=countr_zero(rest);
            rest &= rest-1;
            price_checks[i].push_back(j);
        }
    }
    constexpr int scale=1024;
    int initial_bound=0;
    for (int v : least) initial_bound += v;
    vector<vector<Node>> layers(1, {{{0,{}},0,initial_bound,dual_floor,0,-1,-1,0}});
    long long generated=0, dominated=0, trimmed=0;

    for (int step=0; step<steps; ++step) {
        vector<Node> next;
        unordered_map<Key,int,Hash> index;
        auto& previous = layers.back();
        unordered_map<U,Cut> cut_cache;
        for (int p=0; p<int(previous.size()); ++p) {
            auto& state = previous[p];
            U todo = full ^ state.key.done;
            auto advance = [&](int slot, U done, int op) {
                Placement placement = state.key.placement;
                array<int, tiers+1> occupancy{};
                int live=0;
                if (op >= 0) {
                    auto [it, fresh] = cut_cache.try_emplace(done);
                    auto& cut = it->second;
                    if (fresh) {
                        U pending = full ^ done;
                        for (const auto& v : values) {
                            if (!v.home || (!(v.consumers & pending) && !v.outgoing)) continue;
                            ++cut.fixed[v.home];
                            ++cut.total_fixed;
                        }
                        for (int i=0;i<steps;++i) {
                            auto& v=values[variables[i]];
                            if ((v.consumers & pending) || v.outgoing)
                                cut.changing |= U(1)<<i;
                        }
                    }
                    placement = placement.retain(cut.changing);
                    occupancy = cut.fixed;
                    live = cut.total_fixed + popcount(placement.low | placement.middle | placement.high);
                    for (int t=1;t<=tiers;++t)
                        occupancy[t] += popcount(placement.on_tier(t));
                }
                int options=domain[slot];
                U assigned = op<0 ? (U(1)<<(slot+1))-1 : (done<<incoming) | ((U(1)<<incoming)-1);
                int slack=0;
                array<int,tiers+1> rebate{};
                for (int j : price_checks[slot]) {
                    auto& row=prices[j];
                    if (row.members & ~assigned) continue;
                    U rest=row.members & ~(U(1)<<slot);
                    int count=popcount(state.key.placement.on_tier(row.tier) & rest);
                    slack += (row.capacity-count)*row.price;
                    rebate[row.tier] += row.price;
                }
                auto& dst=values[variables[slot]];
                while (options) {
                    int t=countr_zero(unsigned(options));
                    options &= options-1;
                    int spent=state.spent+t*dst.weight;
                    int estimate=state.estimate+t*dst.weight-least[slot];
                    int priced=state.priced+excess[slot][t]+slack-rebate[t];
                    if (estimate>cutoff || priced>scale*cutoff || occupancy[t]>=2*t-1) continue;
                    bool valid=true;
                    for (int k : checks[slot]) {
                        auto& c=constraints[k];
                        int count=1+popcount(placement.on_tier(t) & c.members);
                        if (count>c.residual[t]) { valid=false; break; }
                    }
                    if (!valid) continue;
                    ++generated;
                    Key key{done,placement.put(t,U(1)<<slot)};
                    int penalty = state.penalty + live + (op>=0 ? occupancy[1]+occupancy[2] : 0);
                    Node entry{key,spent,estimate,priced,penalty,p,op,t};
                    auto [it,fresh]=index.try_emplace(key,next.size());
                    if (fresh) next.push_back(entry);
                    else {
                        ++dominated;
                        auto& incumbent=next[it->second];
                        if (tie(spent,penalty)<tie(incumbent.spent,incumbent.penalty)) incumbent=entry;
                    }
                }
            };
            if (step<incoming) advance(step,state.key.done,-1);
            else while (todo) {
                int op=countr_zero(todo);
                U bit=U(1)<<op;
                todo ^= bit;
                if (!(dependency[op] & ~state.key.done))
                    advance(incoming+op,state.key.done|bit,op);
            }
        }
        auto rank = [&](const Node& a, const Node& b) {
            auto tie_break = [&](const Node& v) {
                return Hash()(v.key) * (0xd6e8feb86659fd93ULL + 2*U(salt));
            };
            return tuple(a.priced,a.estimate,a.penalty,tie_break(a)) < tuple(b.priced,b.estimate,b.penalty,tie_break(b));
        };
        if (beam && int(next.size())>beam) {
            trimmed += next.size()-beam;
            nth_element(next.begin(),next.begin()+beam,next.end(),rank);
            next.resize(beam);
        }
        layers.push_back(move(next));
        if (layers.back().empty()) break;
    }
    cout << "stats " << generated << ' ' << dominated << ' ' << trimmed << ' '
         << layers.size()-1 << ' ' << layers.back().size() << '\n';
    if (int(layers.size()) != steps+1) return 0;
    auto& final=layers.back();
    vector<int> ordering(final.size());
    for (int i=0;i<int(final.size());++i) ordering[i]=i;
    sort(ordering.begin(),ordering.end(),[&](int i,int j) {
        return tie(final[i].spent,final[i].penalty)<tie(final[j].spent,final[j].penalty);
    });
    for (const auto& node : final) assert(node.priced == scale*node.spent);
    for (int j=0;j<min(24,int(ordering.size()));++j) {
        int id=ordering[j];
        cout << "solution " << final[id].spent << ' ' << final[id].penalty;
        vector<pair<int,int>> edits;
        for (int depth=steps;depth;--depth) {
            auto& node=layers[depth][id];
            edits.push_back({node.op,node.tier});
            id=node.parent;
        }
        reverse(edits.begin(),edits.end());
        for (auto [op,t] : edits) cout << ' ' << op << ' ' << t;
        cout << '\n';
    }
}
