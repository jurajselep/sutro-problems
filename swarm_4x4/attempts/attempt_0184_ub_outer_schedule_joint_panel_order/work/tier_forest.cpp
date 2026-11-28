// Place the live forests and selected neighboring intervals at each fixed-operation cut.
#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <unordered_map>
#include <vector>

constexpr int MAX_OUTPUTS = 8;
constexpr int MAX_EXTRA = 12;
constexpr int TIERS = 8;
using Slots = std::array<int, TIERS+1>;

struct Extra { int birth, end, reads, reference, value; };
struct Output { std::array<int,3> reference; unsigned masks; int rootTier; };
struct Cut { Slots free{}; int output, mask, reference; };
struct Move { int gap, output, left, right, tier; };
struct Key {
    std::array<uint64_t,MAX_OUTPUTS> forest{};
    uint64_t extras = 0;
    unsigned changed = 0;
    bool operator==(const Key&) const = default;
};

struct KeyHash {
    size_t operator()(const Key& k) const {
        size_t hash = k.extras * 11995408973635179863ULL + k.changed;
        for (auto f : k.forest)
            hash = std::rotl(hash,17) ^ (f * 11400714819323198485ULL);
        return hash;
    }
};

struct State {
    Key key;
    Slots used{};
    std::array<uint32_t,MAX_OUTPUTS*7+MAX_EXTRA> path{};
    unsigned length = 0;
    int cost = 0;
    double signal = 0;
    double rank() const { return cost + signal; }

    void append(int gap, int out, int left, int right, int tier) {
        path[length++] = gap | ((out+1)<<8) | (left<<12) | (right<<16) | (tier<<20);
    }
};

int getTier(uint64_t word, int part) { return (word >> (4*part)) & 15; }
void setTier(uint64_t& word,int part,int tier) {
    word = (word & ~(uint64_t{15} << (4*part))) | (uint64_t(tier) << (4*part));
}

struct Search {
    int n, period, fixed, width, cutoff, changed, span;
    unsigned requiredBalanced=0;
    double weight, timing, references;
    std::vector<Extra> extra;
    std::vector<Output> output;
    std::vector<Cut> cuts;
    std::vector<std::array<int,MAX_OUTPUTS>> nextProduct;
    std::vector<Slots> nextBlocked;
    std::vector<int> extraMin, productMin;
    std::array<int,MAX_OUTPUTS> rootMin{};
    std::mt19937 rng;
    std::uniform_real_distribution<double> variation{0.0,1.0};
    std::vector<std::array<std::array<double,16>,MAX_OUTPUTS>> jitter;
    uint64_t tried = 0, kept = 0;
    bool exhaustive = true;

    bool room(const State& s,int gap) const {
        for (int t=1;t<=TIERS;++t)
            if (s.used[t] > cuts[gap].free[t]) return false;
        return true;
    }

    int rootsBound(const State& s) const {
        Slots open=cuts.back().free;
        int missing=n;
        for(int j=0;j<n;++j) {
            int t=getTier(s.key.forest[j],15);
            if(t) {
                --missing;
                --open[t];
            }
        }
        for(int i=0;i<int(extra.size());++i)
            if(extra[i].end>period)
                if(int t=getTier(s.key.extras,i)) --open[t];
        int delta=0;
        for(int t=1;t<=TIERS;++t) {
            if(open[t]<0) return 100000;
            int use=std::min(missing,open[t]);
            delta+=use*(t-rootMin[0]);
            missing-=use;
        }
        return missing ? 100000 : delta;
    }

    int unfinished(const State& s) const {
        int cnt=0;
        for (int j=0;j<n;++j) {
            auto f=s.key.forest[j];
            for (int m=1;m<15;++m) cnt += getTier(f,m)!=0;
        }
        return cnt;
    }

    void thin(std::vector<State>& data) {
        std::unordered_map<Key,size_t,KeyHash> seen;
        size_t last=0;
        for (size_t i=0;i<data.size();++i) {
            const auto& state=data[i];
            auto [it, fresh]=seen.emplace(state.key,last);
            if (fresh) {
                data[last++]=state;
            } else {
                auto& previous=data[it->second];
                if (state.cost<previous.cost ||
                    (state.cost==previous.cost && state.signal<previous.signal))
                    previous=state;
            }
        }
        data.resize(last);
        if (last>size_t(width)) {
            exhaustive=false;
            auto byRank=[](const State& a,const State& b) { return a.rank()<b.rank(); };
            std::nth_element(data.begin(),data.begin()+width,data.end(),byRank);
            last=width;
            data.resize(last);
        }
        kept += last;
    }

    void choices(std::vector<State>& next, const State& source,int gap,int j,
                 int a,int b,int reference,int reads,int reserve,int last,int mergeIndex=0) {
        if (b && (a|b)==15 && (requiredBalanced&(1u<<j)) && std::popcount(unsigned(a))!=2)
            return;
        if (b && span>=0 && std::abs(gap-output[j].reference[mergeIndex])>span) return;
        State s=source;
        if(b) {
            auto& f=s.key.forest[j];
            --s.used[getTier(f,a)];
            --s.used[getTier(f,b)];
            setTier(f,a,0);
            setTier(f,b,0);
        }
        if (!room(s,gap)) return;
        for (int t=1;t<=TIERS;++t) {
            if (s.used[t]>=cuts[gap].free[t]) continue;
            if (nextBlocked[gap][t]<=last) continue;
            ++tried;
            int cost=source.cost+t*reads;
            if (cost+reserve>cutoff-fixed) continue;
            State placed=s;
            placed.cost=cost;
            placed.used[t]++;
            placed.append(gap,j,a,b,t);
            if(j<0) setTier(placed.key.extras,a,t);
            else {
                int m=a|b;
                setTier(placed.key.forest[j],m,t);
                if(b) {
                    if ((output[j].masks & (1u<<m))==0) placed.key.changed |= 1u<<j;
                    placed.signal += timing * std::abs(gap-output[j].reference[mergeIndex]);
                    placed.signal += jitter[gap][j][m];
                }
            }
            if (reference) placed.signal+=references*std::abs(t-reference);
            if (cost+reserve+rootsBound(placed)<=cutoff-fixed)
                next.emplace_back(placed);
        }
    }

    void run() {
        std::vector<State> frontier(1);
        std::array<int,MAX_OUTPUTS> arrived{};
        int totalArrived=0;
        int future=2*n;
        for(int j=0;j<n;++j) future+=rootMin[j];
        for(int m:productMin) future+=m;
        for(int i=0;i<int(extra.size());++i) future+=extraMin[i]*extra[i].reads;
        for(int gap=0;gap<=period;++gap) {
            for (int i=0;i<int(extra.size());++i)
                if(extra[i].end==gap)
                    for(auto& s:frontier) {
                        --s.used[getTier(s.key.extras,i)];
                        setTier(s.key.extras,i,0);
                    }
            const auto& cut=cuts[gap];
            frontier.erase(std::remove_if(frontier.begin(),frontier.end(),
                            [&](const State& s){return !room(s,gap);}),frontier.end());
            for(int i=0;i<int(extra.size());++i) {
                if(extra[i].birth!=gap) continue;
                const auto& e=extra[i];
                future-=extraMin[i]*e.reads;
                std::vector<State> next;
                for(const auto& s:frontier) {
                    int merges=int(s.length)-totalArrived-i;
                    int rootCredit=0;
                    for(int j=0;j<n;++j)
                        if(getTier(s.key.forest[j],15)) rootCredit+=rootMin[j]-1;
                    choices(next,s,gap,-1,i,0,e.reference,e.reads,
                            future-merges-rootCredit,e.end-1);
                }
                thin(next);
                frontier=std::move(next);
            }
            if(cut.output>=0) {
                int j=cut.output;
                ++arrived[j];
                ++totalArrived;
                future-=productMin[gap];
                std::vector<State> next;
                int alreadyBorn=std::count_if(extra.begin(),extra.end(),
                    [&](const Extra& e){return e.birth<=gap;});
                for(const auto& s:frontier) {
                    int merges=int(s.length)-(totalArrived-1)-alreadyBorn;
                    int rootCredit=0;
                    for(int k=0;k<n;++k)
                        if(getTier(s.key.forest[k],15)) rootCredit+=rootMin[k]-1;
                    int last=arrived[j]==1 ? nextProduct[gap][j]-1 : gap;
                    choices(next,s,gap,j,cut.mask,0,cut.reference,1,
                            future-merges-rootCredit,last);
                }
                frontier=std::move(next);
            }
            int alreadyBorn=std::count_if(extra.begin(),extra.end(),
                [&](const Extra& e){return e.birth<=gap;});
            std::vector<std::vector<State>> layer(3*n+1);
            for(auto& s:frontier)
                layer[s.length-totalArrived-alreadyBorn].emplace_back(std::move(s));
            frontier.clear();
            for(int l=0;l<=3*n;++l) {
                thin(layer[l]);
                for(auto& s:layer[l]) {
                    int rootCredit=0;
                    for(int j=0;j<n;++j)
                        if(getTier(s.key.forest[j],15)) rootCredit+=rootMin[j]-1;
                    for(int j=0;j<n;++j) {
                        const auto f=s.key.forest[j];
                        std::array<int,4> masks{};
                        int count=0;
                        for(int m=1;m<15;++m)
                            if(getTier(f,m)) masks[count++]=m;
                        for(int i=0;i<count;++i)
                            for(int k=i+1;k<count;++k) {
                                int a=masks[i],b=masks[k];
                                int ref=(a|b)==15 ? output[j].rootTier : 0;
                                int last=gap;
                                if(ref) last=period;
                                else if(count==2) last=nextProduct[gap][j]-1;
                                int credit=ref ? rootMin[j]-1 : 0;
                                choices(layer[l+1],s,gap,j,a,b,ref,1,
                                        future-l-1-rootCredit-credit,last,arrived[j]-count);
                            }
                    }
                    if(span>=0) {
                        bool late=false;
                        for(int j=0;j<n;++j) {
                            int live=0;
                            for(int m=1;m<=15;++m) live+=getTier(s.key.forest[j],m)!=0;
                            int done=arrived[j]-live;
                            if(done<3 && gap>=output[j].reference[done]+span) late=true;
                        }
                        if(late) continue;
                    }
                    s.signal += weight*unfinished(s);
                    if(gap==period && (l!=3*n || std::popcount(s.key.changed)<changed))
                        continue;
                    frontier.emplace_back(std::move(s));
                }
            }
            if(frontier.empty()) {
                std::cerr << "empty at " << gap << " tried " << tried
                          << " kept " << kept << " exhaustive " << exhaustive << '\n';
                return;
            }
        }
        std::sort(frontier.begin(),frontier.end(),[](const State& a,const State& b) {
            return a.cost==b.cost ? a.signal<b.signal : a.cost<b.cost;
        });
        std::cerr << "terminal " << frontier.size() << " tried " << tried
                  << " kept " << kept << " exhaustive " << exhaustive << '\n';
        for(unsigned i=0;i<std::min<size_t>(frontier.size(),12);++i) {
            const auto& s=frontier[i];
            std::cout << (s.cost+fixed) << ':';
            for(unsigned j=0;j<s.length;++j) {
                uint32_t p=s.path[j];
                std::cout << ' ' << (p&255) << ',' << (int((p>>8)&15)-1) << ','
                          << ((p>>12)&15) << ',' << ((p>>16)&15) << ',' << (p>>20);
            }
            std::cout << '\n';
        }
    }
};

int main(int argc,char** argv) {
    if(argc<7 || argc>9) return 2;
    Search s;
    std::ifstream in(argv[1]);
    int nExtra;
    in >> s.n >> nExtra >> s.period >> s.fixed;
    if(!in || s.n<1 || s.n>MAX_OUTPUTS || nExtra>MAX_EXTRA || s.period>255) return 2;
    s.width=std::stoi(argv[2]);
    s.cutoff=std::stoi(argv[3]);
    s.rng.seed(std::stoul(argv[4]));
    s.weight=std::stod(argv[5]);
    s.changed=std::stoi(argv[6]);
    s.span=argc>=8 ? std::stoi(argv[7]) : -1;
    if(argc==9) s.requiredBalanced=std::stoul(argv[8]);
    s.references=s.variation(s.rng) * .85;
    s.timing=.02 + s.variation(s.rng) * .35;
    s.extra.resize(nExtra);
    s.output.resize(s.n);
    s.cuts.resize(s.period+1);
    s.jitter.resize(s.period+1);
    for(auto& e:s.extra) in >> e.birth >> e.end >> e.reads >> e.reference >> e.value;
    for(auto& o:s.output) {
        for(int& g:o.reference) in >> g;
        in >> o.masks >> o.rootTier;
    }
    for(auto& cut:s.cuts) {
        for(int t=1;t<=TIERS;++t) in >> cut.free[t];
        in >> cut.output >> cut.mask >> cut.reference;
    }
    for(int g=s.period;g>=0;--g) {
        for(auto& profile:s.jitter[g])
            for(auto& x:profile) x=s.variation(s.rng)*.3;
    }
    if(!in) return 2;
    s.nextProduct.resize(s.period+1);
    s.nextBlocked.resize(s.period+1);
    s.productMin.resize(s.period+1);
    std::array<int,MAX_OUTPUTS> product;
    product.fill(s.period+1);
    Slots blocked;
    blocked.fill(s.period+1);
    for(int g=s.period;g>=0;--g) {
        s.nextProduct[g]=product;
        if(s.cuts[g].output>=0) product[s.cuts[g].output]=g;
        for(int t=1;t<=TIERS;++t)
            if(s.cuts[g].free[t]<=0) blocked[t]=g;
        s.nextBlocked[g]=blocked;
    }
    auto minimum=[&](int first,int last) {
        for(int t=1;t<=TIERS;++t)
            if(s.nextBlocked[first][t]>last) return t;
        return TIERS+1;
    };
    int firstSeen=0;
    for(int g=0;g<=s.period;++g) {
        int j=s.cuts[g].output;
        if(j<0) continue;
        int last=(firstSeen&(1<<j)) ? g : s.nextProduct[g][j]-1;
        firstSeen|=1<<j;
        s.productMin[g]=minimum(g,last);
    }
    for(auto& e:s.extra) s.extraMin.push_back(minimum(e.birth,e.end-1));
    for(int j=0;j<s.n;++j) s.rootMin[j]=minimum(s.period,s.period);
    s.run();
}
