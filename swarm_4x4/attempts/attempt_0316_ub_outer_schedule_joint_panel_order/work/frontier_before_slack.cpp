#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
using U = uint64_t;
using Wide = __uint128_t;
constexpr int tiers = 7;

struct Key {
    U done;
    Wide placement;
    bool operator==(const Key&) const = default;
};
struct Hash {
    size_t operator()(const Key& key) const {
        return key.done * 0x9e3779b97f4a7c15ULL ^
               (U(key.placement) * 0xbf58476d1ce4e5b9ULL) ^
               (U(key.placement >> 64) * 0x94d049bb133111ebULL);
    }
};
struct Value { U consumers; int birth, weight, home; bool outgoing; };
struct Constraint { U members; array<int,tiers+1> residual; };
struct Node {
    Key key;
    int spent, estimate, priced, penalty, parent, op, tier;
};
int get(Wide packed,int index) { return (packed >> (3*index)) & 7; }

int main() {
    int m, n, incoming, exterior, beam, cutoff, salt;
    if (!(cin >> m >> n >> incoming >> exterior >> beam >> cutoff >> salt)) return 1;
    if (m > 40 || n > 63 || incoming+m > 42) return 2;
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
    constexpr int scale=1024;
    int initial_bound=0;
    for (int v : least) initial_bound += v;
    vector<vector<Node>> layers(1, {{{0,0},0,initial_bound,dual_floor,0,-1,-1,0}});
    long long generated=0, dominated=0, trimmed=0;

    for (int step=0; step<steps; ++step) {
        vector<Node> next;
        unordered_map<Key,int,Hash> index;
        auto& previous = layers.back();
        for (int p=0; p<int(previous.size()); ++p) {
            auto& state = previous[p];
            U todo = full ^ state.key.done;
            auto advance = [&](int slot, U done, int op) {
                Wide placement = state.key.placement;
                array<int, tiers+1> occupancy{};
                int live=0;
                // During ingress placement preserve every ingress tier until all checks finish.
                if (op >= 0) {
                    int before = steps;
                    for (int i=0;i<n;++i) {
                        auto& v = values[i];
                        if (v.birth >= 0 && !((done>>v.birth)&1)) continue;
                        if (!(v.consumers & (full ^ done)) && !v.outgoing) continue;
                        if (v.home) { ++occupancy[v.home]; ++live; }
                    }
                    for (int i=0;i<before;++i) {
                        int t=get(placement,i);
                        if (!t) continue;
                        auto& v=values[variables[i]];
                        if ((v.consumers & (full ^ done)) || v.outgoing) {
                            ++occupancy[t]; ++live;
                        } else {
                            placement ^= Wide(t) << (3*i);
                        }
                    }
                }
                int options=domain[slot];
                auto& dst=values[variables[slot]];
                while (options) {
                    int t=countr_zero(unsigned(options));
                    options &= options-1;
                    int spent=state.spent+t*dst.weight;
                    int estimate=state.estimate+t*dst.weight-least[slot];
                    int priced=state.priced+excess[slot][t];
                    if (estimate>cutoff || priced>scale*cutoff || occupancy[t]>=2*t-1) continue;
                    bool valid=true;
                    for (int k : checks[slot]) {
                        auto& c=constraints[k];
                        int count=1;
                        U rest=c.members & ~(U(1)<<slot);
                        while (rest) {
                            int i=countr_zero(rest);
                            rest &= rest-1;
                            count += get(placement,i)==t;
                        }
                        if (count>c.residual[t]) { valid=false; break; }
                    }
                    if (!valid) continue;
                    ++generated;
                    Key key{done,placement | (Wide(t)<<(3*slot))};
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
