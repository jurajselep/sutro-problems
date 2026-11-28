#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>

using Mask=uint64_t;
constexpr int T=8;
using Price=std::array<int,T>;
struct Job { Mask deps=0; };
struct Value { Mask uses=0; int source, tier; bool escapes; Price base; };
struct Label {
    Mask done=0;
    int paid=0, area=0, distance=0;
    std::vector<Price> prices;
    std::vector<int> order;
};

struct Window {
    int n,m,beam,keep,band,offset,penalty,stepPenalty;
    Price frozen;
    std::vector<Job> jobs;
    std::vector<Value> values;
    std::vector<Price> prices;
    long long transitions, dominated, trimmed;

    static void normalize(Price& p, int& paid) {
        int low=*std::min_element(p.begin(),p.end());
        paid+=low;
        for(int& x:p) x-=low;
    }
    bool alive(int v, Mask done) const {
        const auto& x=values[v];
        return (x.source<0 || (done&(Mask{1}<<x.source))) &&
               (x.escapes || (x.uses&~done));
    }
    bool dominates(const Label& a, const Label& b, const std::vector<int>& live) const {
        int delta=a.paid-b.paid;
        if (delta>0 || a.area>b.area || a.distance>b.distance) return false;
        for (int v:live) {
            int difference=0;
            for(int t=0;t<T;++t)
                difference=std::max(difference,a.prices[v][t]-b.prices[v][t]);
            delta+=difference;
            if(delta>0) return false;
        }
        return true;
    }
    bool run() {
        if (!(std::cin>>n>>m>>beam>>keep>>band>>offset>>penalty>>stepPenalty)) return false;
        jobs.assign(n,{}); values.resize(m); prices.resize(n-1);
        for(int& k:frozen) std::cin>>k;
        for(auto& x:values) {
            int k;
            std::cin>>x.source>>x.escapes>>x.tier>>k;
            x.uses=0;
            while(k--) { int i; std::cin>>i; x.uses|=Mask{1}<<i; }
            for(int& p:x.base) std::cin>>p;
        }
        for(const auto& x:values)
            if(x.source>=0)
                for(Mask pending=x.uses;pending;pending&=pending-1)
                    jobs[std::countr_zero(pending)].deps|=Mask{1}<<x.source;
        for(auto& row:prices) for(int& p:row) std::cin>>p;
        transitions=dominated=trimmed=0;
        Label first;
        first.paid=-offset;
        first.prices.resize(m);
        for(int v=0;v<m;++v) {
            first.prices[v]=values[v].base;
            normalize(first.prices[v],first.paid);
        }
        std::vector<Label> layer;
        layer.push_back(std::move(first));
        for(int depth=0;depth<n;++depth) {
            std::unordered_map<Mask,std::vector<Label>> next;
            for(const auto& label:layer) {
                if(depth>band && !(label.done&(Mask{1}<<(depth-band-1)))) continue;
                for(int k=std::max(0,depth-band);k<n && k<=depth+band;++k) {
                    Mask bit=Mask{1}<<k;
                    if ((label.done&bit)||(jobs[k].deps&~label.done)) continue;
                    ++transitions;
                    Label child=label;
                    child.done|=bit;
                    child.order.push_back(k);
                    child.distance+=std::abs(k-depth);
                    std::vector<int> live;
                    if(depth<n-1) {
                        const auto& price=prices[depth];
                        Price occupancy=frozen;
                        for(int v=0;v<m;++v) if(alive(v,child.done)) {
                            live.push_back(v);
                            ++occupancy[values[v].tier];
                            for(int t=0;t<T;++t) child.prices[v][t]+=price[t];
                            normalize(child.prices[v],child.paid);
                        }
                        for(int t=0;t<T;++t)
                            child.area+=std::max(0,occupancy[t]-(2*t+1));
                    }
                    auto& group=next[child.done];
                    if(depth<n-1) {
                        if(std::any_of(group.begin(),group.end(),[&](const Label& x){
                            return dominates(x,child,live);
                        })) { ++dominated; continue; }
                        auto removed=std::erase_if(group,[&](const Label& x) {
                            return dominates(child,x,live);
                        });
                        dominated+=removed;
                    }
                    group.push_back(std::move(child));
                }
            }
            layer.clear();
            for(auto& [mask,group]:next)
                for(auto& label:group) layer.push_back(std::move(label));
            auto merit=[&](const Label& label) {
                return label.paid+label.area*penalty+label.distance*stepPenalty;
            };
            auto less=[&](const Label& a,const Label& b) {
                return merit(a)!=merit(b) ? merit(a)<merit(b) : a.order<b.order;
            };
            int cap=depth==n-1 ? keep : beam;
            if((int)layer.size()>cap) {
                trimmed+=layer.size()-cap;
                std::nth_element(layer.begin(),layer.begin()+cap,layer.end(),less);
                layer.resize(cap);
            }
            if(depth==n-1) std::sort(layer.begin(),layer.end(),less);
        }
        for(auto& result:layer) {
            std::cout<<"order "<<result.paid<<' '<<result.area<<' '<<result.distance;
            for(int k:result.order) std::cout<<' '<<k;
            std::cout<<'\n';
        }
        std::cout<<"end "<<transitions<<' '<<dominated<<' '<<trimmed<<'\n'<<std::flush;
        return true;
    }
};
int main() {
    std::ios::sync_with_stdio(false);
    Window window;
    while(window.run()) {}
}
