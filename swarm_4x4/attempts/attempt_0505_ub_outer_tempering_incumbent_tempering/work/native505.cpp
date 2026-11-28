// Simultaneous schedule and tier annealing for an arbitrary fixed SSA DAG.
// The overload penalty permits temporarily crossing a saturated tier cut.
#include <algorithm>
#include <array>
#include <cmath>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;

constexpr int LIMIT = 280;
constexpr int TIERS = 7;

struct State {
    array<int, LIMIT> order{}, birth{}, end{}, tier{};
    array<array<short, LIMIT>, TIERS+1> load{};
    int cost = 0;
    int excess = 0;
};

int main(int argc, char** argv) {
    if (argc != 5) return 2;
    mt19937_64 random(stoull(argv[2]));
    const long steps = stol(argv[3]);
    ofstream out(argv[4]);
    int count, outputs;
    ifstream in(argv[1]);
    in >> count >> outputs;
    int n = count+32;
    if (n>=LIMIT-2) return 2;
    array<int, LIMIT> source_a{}, source_b{}, weight{};
    array<bool, LIMIT> result{};
    State state;
    for (int i = 0; i<count; ++i) {
        int v = i+32;
        in >> source_a[v] >> source_b[v];
        ++weight[source_a[v]];
        if (source_b[v]>=0) ++weight[source_b[v]];
        state.order[i] = v;
    }
    for (int i = 0; i<outputs; ++i) {
        int v;
        in >> v;
        result[v] = true;
        ++weight[v];
    }
    for (int v = 0; v<n; ++v) {
        in >> state.tier[v];
        if (state.tier[v] < 1 || state.tier[v] > TIERS) return 2;
        state.cost += weight[v]*state.tier[v];
    }

    vector<int> hot;
    array<vector<int>, LIMIT> neighbors;
    for (int v = 32; v < n; ++v) {
        bool focus;
        in >> focus;
        if (focus) hot.push_back(v);
        for (int a : {source_a[v], source_b[v]}) {
            if (a >= 32) {
                neighbors[v].push_back(a);
                neighbors[a].push_back(v);
            }
        }
    }

    auto rebuild = [&](State& s) {
        s.end.fill(0);
        for (int i = 0; i<count; ++i) s.birth[s.order[i]] = i+1;
        for (int i = 0; i<count; ++i) {
            int a = source_a[s.order[i]], b = source_b[s.order[i]];
            if (s.birth[a]>i || (b>=0 && s.birth[b]>i)) return false;
            s.end[a] = i+1;
            if (b>=0) s.end[b] = i+1;
        }
        for (auto& row : s.load) row.fill(0);
        for (int v = 0; v<n; ++v) {
            if (result[v]) s.end[v] = count+1;
            if (s.end[v] > s.birth[v]) {
                ++s.load[s.tier[v]][s.birth[v]];
                --s.load[s.tier[v]][s.end[v]];
            }
        }
        s.excess = 0;
        for (int t = 1; t<=TIERS; ++t) {
            int active = 0;
            for (int gap = 0; gap<=count; ++gap) {
                active += s.load[t][gap];
                s.load[t][gap] = active;
                s.excess += max(0,active-(2*t-1));
            }
        }
        return true;
    };

    auto recolor = [&](State& s, int v, int new_tier) {
        int old_tier = s.tier[v];
        if (new_tier == old_tier) return;
        for (int gap = s.birth[v]; gap<s.end[v]; ++gap) {
            if (s.load[old_tier][gap]-- > (2*old_tier-1)) --s.excess;
            if (s.load[new_tier][gap]++ >= (2*new_tier-1)) ++s.excess;
        }
        s.tier[v] = new_tier;
        s.cost += weight[v]*(new_tier-old_tier);
    };

    if (!rebuild(state) || state.excess) return 3;
    State best = state;
    int valid = 0, accepted = 0;
    auto save = [&](long iteration) {
        out << best.cost << ' ' << iteration << '\n';
        for (int i=0;i<count;++i) out << best.order[i] << ' ';
        out << '\n';
        for (int i=0;i<n;++i) out << best.tier[i] << ' ';
        out << '\n';
        out.flush();
        cout << "best " << best.cost << " at " << iteration << '\n';
    };
    save(0);
    const int cycle = 260000;
    for (long i = 1; i<=steps; ++i) {
        int epoch = i%cycle;
        if (!epoch) state = best;
        double frac = double(epoch)/cycle;
        double temp = epoch<cycle/16 ? 2.8 : 1.25*(1-frac)+.18;
        double penalty = 3.0+9*frac;
        int type = random()%100;
        double objective = state.cost+penalty*state.excess;
        double room = -temp*log(max(1e-15,generate_canonical<double,53>(random)));
        if (type < 64) {
            int v = random()%n;
            int current = state.tier[v], alt = 1+random()%5;
            int partner = -1;
            if (type<39) {
                partner = random()%n;
                alt = state.tier[partner];
            }
            if (alt==current) continue;
            recolor(state,v,alt);
            if (partner>=0) recolor(state,partner,current);
            if (state.cost+penalty*state.excess > objective+room) {
                if (partner>=0) recolor(state,partner,alt);
                recolor(state,v,current);
                continue;
            }
        } else {
            int a = random()%count;
            int range = type<93 ? 4 : 17;
            int b = clamp(a+int(random()%(2*range+1))-range,0,count-1);
            if (a==b) continue;
            State trial = state;
            if (type >= 88 && !hot.empty()) {
                int root = hot[random() % hot.size()];
                if (neighbors[root].empty()) continue;
                int partner = neighbors[root][random() % neighbors[root].size()];
                int k = state.birth[root] - 1;
                int radius = type >= 96 ? 34 : 12;
                int cut = clamp(k + int(random() % (2*radius+1)) - radius, 0, count);
                const int first = state.birth[root] < state.birth[partner] ? root : partner;
                const int second = first == root ? partner : root;
                int offset = 0;
                for (int j = 0; j <= count; ++j) {
                    if (j == cut) {
                        trial.order[offset++] = first;
                        trial.order[offset++] = second;
                    }
                    if (j < count && state.order[j] != root && state.order[j] != partner)
                        trial.order[offset++] = state.order[j];
                }
            } else if (type<75) {
                swap(trial.order[a],trial.order[b]);
            } else if (a<b) {
                rotate(trial.order.begin()+a,trial.order.begin()+a+1,trial.order.begin()+b+1);
            } else {
                rotate(trial.order.begin()+b,trial.order.begin()+a,trial.order.begin()+a+1);
            }
            if (!rebuild(trial)) continue;
            ++valid;
            if (trial.cost+penalty*trial.excess>objective+room) continue;
            state = trial;
        }
        ++accepted;
        if (state.excess==0 && state.cost<best.cost) {
            best = state;
            save(i);
        }
    }
    cout << "done " << best.cost << " steps " << steps << " valid reschedules " << valid
         << " accepted " << accepted << '\n';
}
