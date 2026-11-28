#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cmath>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <vector>

constexpr int capacity = 200;
constexpr int tiers = 7;
struct Node { int code, left, right; };
struct State {
    std::array<int,capacity> order, tier, left, right;
    int score;
};
int count, operations;
std::array<int,16> outputs;
std::array<int,capacity> semantic;
std::array<Node,capacity> nodes;
std::mt19937 rng;
int pick(int limit) { return rng() % limit; }
double uniform() { return std::generate_canonical<double, 32>(rng); }

struct Trace {
    std::array<int,capacity> birth, end, reads;
    bool analyze(const State& st) {
        birth.fill(0);
        end.fill(0);
        reads.fill(0);
        for (int i=0;i<operations;++i) {
            int v=st.order[i];
            birth[v]=i+1;
        }
        for (int i=0;i<operations;++i) {
            int v=st.order[i];
            for (int s : {st.left[v],st.right[v]}) {
                if (s < 0) continue;
                if (birth[s]>=i+1) return false;
                end[s]=i+1;
                ++reads[s];
            }
        }
        for (int v : outputs) {
            end[v]=operations+1;
            ++reads[v];
        }
        for (int v=0;v<32;++v) end[v]=std::max(end[v],1);
        return true;
    }
    int assign_cost(const State& st, int* issue_time=nullptr, int* issue_tier=nullptr) {
        int occupancy[capacity+1][tiers+1]{};
        int cost=0;
        for (int v=0;v<count;++v) {
            int t=st.tier[v];
            cost+=t*reads[v];
            if (end[v]>birth[v]) {
                ++occupancy[birth[v]][t];
                --occupancy[end[v]][t];
            } else if(v>=32) {
                // Keep every instruction live during the native run.
                return -1;
            }
        }
        int live[tiers+1]{};
        for (int i=0;i<=operations;++i)
            for (int t=1;t<=tiers;++t) {
                live[t]+=occupancy[i][t];
                if (live[t]>2*t-1) {
                    if(issue_time) *issue_time=i;
                    if(issue_tier) *issue_tier=t;
                    return -1;
                }
            }
        return cost;
    }
    int repair(State& st) {
        for (int attempt=0;attempt<6;++attempt) {
            int pos=-1,t=-1;
            int price=assign_cost(st,&pos,&t);
            if (price>=0 || t<1 || t==tiers) return price;
            int cheapest=-1, threshold=9999999;
            for (int v=0;v<count;++v)
                if (st.tier[v]==t && birth[v]<=pos && end[v]>pos) {
                    int priority=4*reads[v]+pick(9);
                    if (priority<threshold) { cheapest=v; threshold=priority; }
                }
            if (cheapest<0) return -1;
            ++st.tier[cheapest];
        }
        return -1;
    }
};

void write_ir(const State& st, const Trace& trace, const std::string& file) {
    std::array<int,capacity> addresses{};
    std::array<int,tiers*tiers+1> occupied{};
    std::ofstream out(file);
    auto place=[&](int v,int i) {
        int t=st.tier[v];
        for (int a=(t-1)*(t-1)+1;a<=t*t;++a)
            if (occupied[a]<=i) {
                addresses[v]=a;
                occupied[a]=trace.end[v];
                return;
            }
        std::abort();
    };
    for (int v=0;v<32;++v) {
        place(v,0);
        out<<(v?",":"")<<addresses[v];
    }
    out<<"\n";
    const char* names[]={"copy","add","sub","mul"};
    for(int i=0;i<operations;++i) {
        int v=st.order[i];
        place(v,i+1);
        out<<names[nodes[v].code]<<" "<<addresses[v]<<","<<addresses[st.left[v]];
        if (st.right[v]>=0) out<<","<<addresses[st.right[v]];
        out<<"\n";
    }
    for (int i=0;i<16;++i) out<<(i?",":"")<<addresses[outputs[i]];
    out<<"\n";
}


bool coupled(State& st, const Trace& trace) {
    const int center=st.order[pick(operations)];
    std::vector<int> packet, rest;
    bool routing=pick(100)<33;
    if (routing) {
        if (nodes[center].code!=0) return false;
        std::vector<int*> routes;
        for (int i=trace.birth[center];i<operations;++i) {
            int v=st.order[i];
            if(nodes[v].code==0) continue;
            for (int* src : {&st.left[v],&st.right[v]})
                if (*src>=0 && semantic[*src]==semantic[center])
                    routes.push_back(src);
        }
        if(routes.size()<2) return false;
        int mask=pick(1<<std::min<int>(routes.size(),10));
        bool changed=false;
        for(int i=0;i<int(routes.size()) && i<10;++i) {
            int& source=*routes[i];
            if(mask&(1<<i)) {
                int next=(source==center ? st.left[center] : center);
                changed|=next!=source;
                source=next;
            }
        }
        return changed;
    }
    for(int i=0;i<operations;++i) {
        int v=st.order[i];
        if(v==center || st.left[v]==center || st.right[v]==center)
            packet.push_back(v);
        else rest.push_back(v);
    }
    if(packet.size()<3 || packet.size()>6 || nodes[center].code==0)
        return false;
    const int span=1<<pick(5);
    const int bias = pick(2)*2-1;
    for(int v:packet) {
        int lo=0,hi=rest.size();
        for(int k=0;k<int(rest.size());++k) {
            int w=rest[k];
            if(w==st.left[v] || w==st.right[v]) lo=k+1;
            if(st.left[w]==v || st.right[w]==v) hi=std::min(hi,k);
        }
        if(lo>hi) return false;
        int t=trace.birth[v]-1;
        int target=std::clamp(t + bias*pick(span+1) - int(packet.size())/2,lo,hi);
        rest.insert(rest.begin()+target,v);
    }
    std::copy(rest.begin(),rest.end(),st.order.begin());
    return true;
}


std::array<bool,capacity> linear_form, quadratic, tile_effect;

void mark_tile(const State& st) {
    for(int v=32;v<count;++v) {
        int l=st.left[v],r=st.right[v],code=nodes[v].code;
        quadratic[v]=(code==3 || quadratic[l] || (r>=0 && quadratic[r]));
        linear_form[v]=(code==1 || code==2) && !quadratic[v];
        tile_effect[v]=tile_effect[l] || (r>=0 && tile_effect[r]) || linear_form[v];
    }
}

bool rotate_reduction(State& st, const Trace& trace) {
    int outer=st.order[pick(operations)];
    if((nodes[outer].code!=1 && nodes[outer].code!=2) || !quadratic[outer] || !tile_effect[outer])
        return false;
    int& branch=pick(2)?st.left[outer]:st.right[outer];
    int& peer=(&branch==&st.left[outer])?st.right[outer]:st.left[outer];
    if(branch<32 || (nodes[branch].code!=1 && nodes[branch].code!=2) || trace.reads[branch]!=1)
        return false;
    int inner=branch;
    int& leaf=pick(2)?st.left[inner]:st.right[inner];
    int branch_sign = (&branch==&st.right[outer] && nodes[outer].code==2)?-1:1;
    int peer_sign = (&peer==&st.right[outer] && nodes[outer].code==2)?-1:1;
    int leaf_sign=branch_sign*((&leaf==&st.right[inner] && nodes[inner].code==2)?-1:1);
    if(leaf==peer || leaf_sign!=peer_sign) return false;
    std::swap(leaf,peer);
    int position=-1, latest=-1, user=-1;
    for(int k=0;k<operations;++k) {
        int v=st.order[k];
        if(v==inner) position=k;
        if(v==outer) user=k;
        if(v==st.left[inner] || v==st.right[inner]) latest=k;
    }
    if(latest>position) {
        int at=latest + pick(user-latest);
        std::rotate(st.order.begin()+position,st.order.begin()+position+1,st.order.begin()+at+1);
    }
    return true;
}

bool move(State& st,const Trace& trace) {
    if(pick(100)<22) return rotate_reduction(st,trace);
    if (pick(100)<45) return coupled(st,trace);
    int mode=pick(100);
    int i=pick(operations), v=st.order[i];
    if (mode<49) {
        int min_pos=std::max(trace.birth[st.left[v]],st.right[v]<0?0:trace.birth[st.right[v]]);
        int max_pos=operations-1;
        for(int j=i+1;j<operations;++j) {
            int w=st.order[j];
            if(st.left[w]==v || st.right[w]==v) { max_pos=j-1; break; }
        }
        int radius=1<<pick(6);
        const int lo=std::max(min_pos,i-radius), hi=std::min(max_pos,i+radius);
        int goal=lo+pick(hi-lo+1);
        if (goal==i) return false;
        if (goal<i) std::rotate(st.order.begin()+goal,st.order.begin()+i,st.order.begin()+i+1);
        else std::rotate(st.order.begin()+i,st.order.begin()+i+1,st.order.begin()+goal+1);
    } else if(mode<70) {
        v=pick(count);
        int new_tier=std::clamp(st.tier[v]+pick(5)-2,1,tiers);
        if(new_tier==st.tier[v]) return false;
        st.tier[v]=new_tier;
    } else if(mode<92) {
        v=pick(count);
        const int w=pick(count);
        if(st.tier[v]==st.tier[w]) return false;
        std::swap(st.tier[v], st.tier[w]);
    } else {
        int& src=st.right[v]>=0 && pick(2) ? st.right[v] : st.left[v];
        if (trace.reads[src]<=1 && src>=32) return false;
        std::vector<int> choices;
        for(int s=0;s<count;++s)
            if(s!=src && semantic[s]==semantic[src] && trace.birth[s]<i+1)
                choices.push_back(s);
        if(choices.empty()) return false;
        src=choices[pick(choices.size())];
    }
    return true;
}

int main(int argc,char** argv) {
    if (argc!=5) return 2;
    rng.seed(std::stoul(argv[1]));
    double seconds=std::stod(argv[2]);
    State seed{};
    std::ifstream in(argv[3]);
    in>>operations;
    count=32+operations;
    if(count>=capacity) return 3;
    for(int v=0;v<32;++v) {
        in>>seed.tier[v];
        semantic[v]=v;
    }
    for(int v=32;v<count;++v) {
        auto& op=nodes[v];
        in>>op.code>>op.left>>op.right>>seed.tier[v];
        seed.order[v-32]=v;
        seed.left[v]=op.left;
        seed.right[v]=op.right;
        semantic[v]=op.code==0 ? semantic[op.left] : v;
    }
    for(int& o : outputs) in>>o;
    mark_tile(seed);
    Trace tr{};
    if(!tr.analyze(seed) || (seed.score=tr.assign_cost(seed))<0) return 4;
    std::cout<<"seed "<<seed.score<<std::endl;
    State best=seed, current=seed;
    auto started=std::chrono::steady_clock::now();
    long long trials=0, valid=0, accepted=0;
    auto elapsed=[&] {return std::chrono::duration<double>(std::chrono::steady_clock::now()-started).count();};
    write_ir(best,tr,argv[4]);
    while (elapsed()<seconds) {
        current=best;
        tr.analyze(current);
        for (int i=0;i<75000;++i) {
            if ((i%1000==0) && elapsed()>=seconds) break;
            double temperature=(1.35 + .55*pick(4))*std::pow(.12,i/75000.0);
            auto next=current;
            if(!move(next,tr)) continue;
            ++trials;
            Trace next_trace{};
            if(!next_trace.analyze(next)) continue;
            next.score=next_trace.repair(next);
            if(next.score<0) continue;
            ++valid;
            if(next.score<best.score) {
                best=next;
                write_ir(best,next_trace,argv[4]);
                std::cout<<"best "<<best.score<<" elapsed "<<elapsed()<<std::endl;
            }
            if(next.score<=current.score || uniform()<std::exp((current.score-next.score)/temperature)) {
                current=next;
                tr=next_trace;
                ++accepted;
            }
        }
    }
    std::cout<<"done "<<best.score<<" trials "<<trials<<" valid "<<valid<<" accepted "<<accepted<<std::endl;
}
