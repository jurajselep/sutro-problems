#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <climits>
#include <functional>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <vector>

using namespace std;
using Clock = chrono::steady_clock;
constexpr int STRIDE = 160, ARITHMETIC = 150, SCALE = 4096;
constexpr int MAX_NODES = 12;
using Copy = pair<int, int>;

struct Shape {
    vector<Copy> copies;
    vector<int> parent;
    auto operator<=>(const Shape&) const = default;
};

struct Root {
    vector<int> rank;
    int birth, high;
    vector<int> uses;
    Shape base;
};

struct Variant {
    Shape shape;
    vector<int> delta;
    bool firstMoved;
};

int numPrices, tiers;
vector<int> clocks;
vector<vector<vector<int>>> prefix;
vector<int> baseline;
vector<Root> roots;
map<array<int, 3>, vector<int>> intervalMemo;

const vector<int>& price(int b, int e, int w) {
    int l = upper_bound(clocks.begin(), clocks.end(), b) - clocks.begin();
    int r = upper_bound(clocks.begin(), clocks.end(), e) - clocks.begin();
    auto [it, inserted] = intervalMemo.try_emplace({l, r, w});
    auto& result = it->second;
    if (!inserted) return result;
    result.resize(numPrices);
    for (int p = 0; p < numPrices; ++p) {
        int minCost = (tiers + 1) * w * SCALE;
        for (int t = 0; t < tiers; ++t)
            minCost = min(minCost, (t + 1) * w * SCALE + prefix[p][r][t] - prefix[p][l][t]);
        result[p] = minCost;
    }
    return result;
}

int copyClock(const Root& root, int gap) {
    return gap * STRIDE + root.rank[gap];
}

vector<int> contribution(const Root& root, const Shape& shape) {
    array<int, MAX_NODES> birth{}, end{}, weight{};
    birth[0] = root.birth;
    int n = shape.copies.size();
    assert(n + 1 <= MAX_NODES);
    for (int i = 0; i < n; ++i) {
        auto [gap, p] = shape.copies[i];
        int b = copyClock(root, gap);
        birth[i + 1] = b;
        end[p] = max(end[p], b);
        ++weight[p];
    }
    for (int i = 0; i < int(root.uses.size()); ++i) {
        int p = shape.parent[i];
        end[p] = max(end[p], root.uses[i] * STRIDE + ARITHMETIC);
        ++weight[p];
    }
    vector<int> result(numPrices);
    for (int i = 0; i <= n; ++i) {
        assert(birth[i] < end[i] && weight[i] > 0);
        const auto& x = price(birth[i], end[i], weight[i]);
        for (int p = 0; p < numPrices; ++p) result[p] += x[p];
    }
    return result;
}

int readClock(const Root& root, const Shape& shape) {
    int result = INT_MAX;
    for (auto [gap, p] : shape.copies)
        if (p == 0) result = min(result, copyClock(root, gap));
    for (int i = 0; i < int(root.uses.size()); ++i)
        if (shape.parent[i] == 0)
            result = min(result, root.uses[i] * STRIDE + ARITHMETIC);
    return result;
}

bool normalize(const Root& root, Shape& s) {
    int n = s.copies.size();
    array<int, MAX_NODES> remap{}, degree{}, pos{};
    vector<int> index(n);
    iota(index.begin(), index.end(), 0);
    sort(index.begin(), index.end(), [&](int x, int y) { return s.copies[x].first < s.copies[y].first; });
    for (int j = 0; j < n; ++j) remap[index[j] + 1] = j + 1;
    pos[0] = root.birth;
    Shape normalized = s;
    for (int j = 0; j < n; ++j) {
        auto [gap, old] = s.copies[index[j]];
        int p = remap[old];
        int clock = copyClock(root, gap);
        if (p > j || pos[p] >= clock || (j && pos[j] == clock)) return false;
        normalized.copies[j] = {gap, p};
        pos[j + 1] = clock;
        ++degree[p];
    }
    for (int j = 0; j < int(s.parent.size()); ++j) {
        int p = remap[s.parent[j]];
        if (pos[p] >= root.uses[j] * STRIDE + ARITHMETIC) return false;
        normalized.parent[j] = p;
        ++degree[p];
    }
    if (any_of(degree.begin(), degree.begin() + n + 1, [](int x) { return x == 0; })) return false;
    s = std::move(normalized);
    return true;
}

template <class Emit>
void edits(const Root& root, const Shape& seed, Emit emit) {
    auto submit = [&](Shape s) {
        if (normalize(root, s) && s != seed) emit(std::move(s));
    };
    int n = seed.copies.size();
    int last = root.uses.back();
    int first = root.birth ? root.birth / STRIDE + 1 : 0;

    for (int i = 0; i < n; ++i) {
        // Relocate an existing copy or alter the source it reads.
        for (int gap = first; gap <= last; ++gap) {
            for (int p = 0; p <= n; ++p) {
                if (p == i + 1) continue;
                Shape s = seed;
                s.copies[i] = {gap, p};
                submit(std::move(s));
            }
        }
        // Coalesce this stage with its parent.
        Shape s = seed;
        int gone = i + 1, parent = seed.copies[i].second;
        auto remap = [=](int p) {
            if (p == gone) p = parent;
            return p - (p > gone);
        };
        s.copies.erase(s.copies.begin() + i);
        for (auto& cp : s.copies) cp.second = remap(cp.second);
        for (int& p : s.parent) p = remap(p);
        submit(std::move(s));
    }

    for (int p = 0; p <= n; ++p) {
        // Split any subset of the stage's outgoing transfers/consumers.
        vector<int> child;
        for (int j = 0; j < n; ++j)
            if (seed.copies[j].second == p) child.push_back(j);
        for (int j = 0; j < int(seed.parent.size()); ++j)
            if (seed.parent[j] == p) child.push_back(n + j);
        for (unsigned mask = 1; mask < (1u << child.size()); ++mask) {
            Shape s = seed;
            for (unsigned j = 0; j < child.size(); ++j) {
                if (!(mask & (1u << j))) continue;
                int id = child[j];
                if (id < n) s.copies[id].second = n + 1;
                else s.parent[id - n] = n + 1;
            }
            s.copies.push_back({first, p});
            for (int gap = first; gap <= last; ++gap) {
                s.copies.back().first = gap;
                submit(s);
            }
        }
    }

    // Reroute one real read between already existing stages.
    for (int i = 0; i < int(seed.parent.size()); ++i)
        for (int p = 0; p <= n; ++p) {
            Shape s = seed;
            s.parent[i] = p;
            submit(std::move(s));
        }
}

// Enumerate both two-copy trees, all consumer assignments, and every
// legal pair of (distinct) arithmetic gaps. There are at most four leaves.
template <class Emit>
void twoStage(const Root& root, Emit emit) {
    int count = root.uses.size();
    int first = root.birth ? root.birth / STRIDE + 1 : 0;
    int assignments = 1;
    for (int i = 0; i < count; ++i) assignments *= 3;
    for (int source : {0, 1}) {
        for (int code = 0; code < assignments; ++code) {
            Shape shape{{{0, 0}, {0, source}}, vector<int>(count)};
            array<int, 3> due{INT_MAX, INT_MAX, INT_MAX};
            for (int j = 0, number = code; j < count; ++j, number /= 3) {
                int p = number % 3;
                shape.parent[j] = p;
                due[p] = min(due[p], root.uses[j]);
            }
            if (due[2] == INT_MAX || (source == 0 && due[1] == INT_MAX)) continue;
            int maxFirst = min(due[1], due[2] - 1);
            for (int a = first; a <= maxFirst; ++a) {
                shape.copies[0].first = a;
                for (int b = a + 1; b <= due[2]; ++b) {
                    shape.copies[1].first = b;
                    emit(shape);
                }
            }
        }
    }
}

int bound(const vector<int>& a, const vector<int>* b = nullptr) {
    int best = INT_MIN;
    for (int p = 0; p < numPrices; ++p)
        best = max(best, baseline[p] + a[p] + (b ? (*b)[p] : 0));
    return best;
}

void emit(int lb, int r, const Shape& a, int s = -1, const Shape* b = nullptr) {
    auto shape = [](int i, const Shape& x) {
        cout << ' ' << i << ' ' << x.copies.size() << ' ' << x.parent.size();
        for (auto [g, p] : x.copies) cout << ' ' << g << ' ' << p;
        for (int p : x.parent) cout << ' ' << p;
    };
    cout << lb;
    shape(r, a);
    if (b) shape(s, *b);
    cout << '\n';
}

int main(int argc, char** argv) {
    auto start = Clock::now();
    int cutoff = argc > 1 ? stoi(argv[1]) : 667;
    int beam = argc > 2 ? stoi(argv[2]) : 0;
    bool singles = argc > 3 && stoi(argv[3]);
    int count, steps;
    cin >> count >> steps >> numPrices >> tiers;
    assert(cin && count > 0);
    clocks.resize(steps);
    for (int& x : clocks) cin >> x;
    prefix.assign(numPrices, vector<vector<int>>(steps + 1, vector<int>(tiers)));
    baseline.assign(numPrices, 0);
    for (int p = 0; p < numPrices; ++p)
        for (int i = 0; i < steps; ++i)
            for (int t = 0; t < tiers; ++t) {
                int value;
                cin >> value;
                prefix[p][i + 1][t] = prefix[p][i][t] + value;
                baseline[p] -= value * (2 * t + 1);
            }
    vector<vector<int>> baseCosts;
    for (int r = 0; r < count; ++r) {
        Root root;
        int n, m, gaps;
        cin >> gaps;
        root.rank.resize(gaps);
        for (int& rank : root.rank) cin >> rank;
        cin >> root.birth >> root.high >> n >> m;
        root.base.copies.resize(n);
        root.base.parent.resize(m);
        root.uses.resize(m);
        for (auto& [g, p] : root.base.copies) cin >> g >> p;
        for (int j = 0; j < m; ++j) cin >> root.uses[j] >> root.base.parent[j];
        assert(m && normalize(root, root.base));
        baseCosts.push_back(contribution(root, root.base));
        for (int p = 0; p < numPrices; ++p) baseline[p] += baseCosts.back()[p];
        roots.push_back(std::move(root));
    }

    vector<vector<Variant>> variants(count);
    long long totalSingles = 0, singleHigh = 0, totalPairs = 0, pairsHigh = 0;
    long long sameRoot = 0, sameHigh = 0, passed = 0, passedHigh = 0;
    int bestPair = INT_MAX;
    int cap = (cutoff - 1) * SCALE;

    auto makeVariant = [&](int r, Shape s) {
        auto d = contribution(roots[r], s);
        for (int p = 0; p < numPrices; ++p) d[p] -= baseCosts[r][p];
        bool moved = roots[r].high && readClock(roots[r], s) != readClock(roots[r], roots[r].base);
        return Variant{std::move(s), std::move(d), moved};
    };

    for (int r = 0; r < count; ++r) {
        auto& pool = variants[r];
        set<Shape> unique;
        edits(roots[r], roots[r].base, [&](Shape s) { unique.insert(std::move(s)); });
        for (const auto& s : unique) {
            auto v = makeVariant(r, s);
            ++totalSingles;
            singleHigh += v.firstMoved;
            int lb = bound(v.delta);
            if (singles && lb <= cap) emit(lb, r, s);
            pool.push_back(std::move(v));
        }
        if (!beam) continue;
        sort(pool.begin(), pool.end(), [](const Variant& x, const Variant& y) {
            return bound(x.delta) < bound(y.delta);
        });
        set<Shape> visited = std::move(unique);
        visited.insert(roots[r].base);
        vector<Variant> extra;
        twoStage(roots[r], [&](Shape s) {
            if (!visited.insert(s).second) return;
            auto v = makeVariant(r, std::move(s));
            ++sameRoot;
            sameHigh += v.firstMoved;
            int lb = bound(v.delta);
            bestPair = min(bestPair, lb);
            if (lb <= cap) {
                ++passed;
                passedHigh += v.firstMoved;
                emit(lb, r, v.shape);
            }
            extra.push_back(std::move(v));
        });
        pool.insert(pool.end(), make_move_iterator(extra.begin()), make_move_iterator(extra.end()));
    }

    vector<vector<int>> minima(count, vector<int>(numPrices, INT_MAX / 4));
    for (int r = 0; r < count; ++r)
        for (const auto& v : variants[r])
            for (int p = 0; p < numPrices; ++p)
                minima[r][p] = min(minima[r][p], v.delta[p]);
    long long rejectedBlocks = 0;
    for (int r = 0; r < count; ++r)
        for (int s = r + 1; s < count; ++s) {
            if (bound(minima[r], &minima[s]) > cap) {
                rejectedBlocks += 1LL * variants[r].size() * variants[s].size();
                continue;
            }
            vector<const Variant*> viable;
            for (const auto& b : variants[s])
                if (bound(b.delta, &minima[r]) <= cap) viable.push_back(&b);
            rejectedBlocks += 1LL * variants[r].size() * (variants[s].size() - viable.size());
            for (const auto& a : variants[r]) {
                if (bound(a.delta, &minima[s]) > cap) {
                    rejectedBlocks += viable.size();
                    continue;
                }
                for (const auto* partner : viable) {
                    const auto& b = *partner;
                    ++totalPairs;
                    bool high = a.firstMoved || b.firstMoved;
                    pairsHigh += high;
                    int lb = bound(a.delta, &b.delta);
                    bestPair = min(bestPair, lb);
                    if (lb <= cap) {
                        ++passed;
                        passedHigh += high;
                        emit(lb, r, a.shape, s, &b.shape);
                    }
                }
            }
        }
    cerr << "block-pruned joint=" << rejectedBlocks << ' ';
    cerr << "base dual max=" << double(*max_element(baseline.begin(), baseline.end()))/SCALE
         << " single variants=" << totalSingles << " first-high=" << singleHigh
         << " two-root pairs=" << totalPairs << " first-high=" << pairsHigh
         << " same-root double edits=" << sameRoot << " first-high=" << sameHigh
         << " promising joint=" << passed << " first-high=" << passedHigh
         << " min joint dual=" << double(bestPair)/SCALE
         << " search seconds=" << chrono::duration<double>(Clock::now()-start).count() << '\n';
}
