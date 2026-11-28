#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <random>
#include <set>
#include <vector>

using namespace std;
constexpr int Max = 210, T = 7, K = 226;
struct Op { int code, a, b; };
struct State {
    array<int,Max> order{};
    array<Op,Max> ops{};
    array<int,Max> root{};
    int count = 0, next = 32;
};
struct Prices {
    int pref[K+1][T]{}, charge=0, slots=0;
};
vector<Prices> prices;
array<int,16> outs;
mt19937 rng;
int pick(int n) {return rng()%n;}
constexpr int invalid = 1e9;
int bound(const State& s, bool overlap, int cutoff=invalid) {
    int birth[Max]{}, end[Max]{}, reads[Max]{}, arith=1, actualBirth[Max]{}, actualEnd[Max]{};
    for(int r=32;r<s.next;r++) actualBirth[r]=-1;
    for(int j=0;j<s.count;j++) {
        int d=s.order[j];
        auto [code,a,b]=s.ops[d];
        if(actualBirth[a]<0 || (b>=0 && actualBirth[b]<0)) return invalid;
        if(code) ++arith;
        end[a]=arith; reads[a]++; actualEnd[a]=j+1;
        if(b>=0) {end[b]=arith; reads[b]++; actualEnd[b]=j+1;}
        birth[d]=arith;
        if(code) ++arith;
        actualBirth[d]=j+1;
    }
    for(int d:outs) {end[d]=K; reads[d]++;actualEnd[d]=s.count+1;}
    bool fork=false;
    for(int j=0;j<s.count;j++) {
        int d=s.order[j];
        if(!reads[d]) return invalid;
        if(s.ops[d].code==0) {
            int r=s.root[d];
            if(actualBirth[r]>=0 && actualBirth[r]<actualEnd[d] && actualBirth[d]<actualEnd[r]) fork=true;
            for(int k=0;k<j && !fork;k++) {
                int q=s.order[k];
                if(s.ops[q].code==0 && s.root[q]==r && actualBirth[d]<actualEnd[q]) fork=true;
            }
        }
    }
    if(overlap && !fork) return invalid;
    int best=0;
    for(const auto& p:prices){
        if(p.slots && p.slots!=s.count) continue;
        int total=-p.charge;
        const int* b=p.slots?actualBirth:birth;
        const int* e=p.slots?actualEnd:end;
        auto add=[&](int v){
            int low=invalid;
            for(int t=0;t<T;t++) low=min(low,1000*(t+1)*reads[v]+p.pref[e[v]][t]-p.pref[b[v]][t]);
            total+=low;
        };
        for(int r=0;r<32;r++) add(r);
        for(int j=0;j<s.count;j++) add(s.order[j]);
        best=max(best,total);
        if(best>cutoff) break;
    }
    return best;
}
void move(State& s,int i,int j){
    if(i<j) rotate(s.order.begin()+i,s.order.begin()+i+1,s.order.begin()+j+1);
    if(j<i) rotate(s.order.begin()+j,s.order.begin()+i,s.order.begin()+i+1);
}
bool reroute(State& s,int d,int j){
    auto& o=s.ops[d];
    int* slot= o.b>=0 && pick(2) ? &o.b : &o.a;
    int r=s.root[*slot];
    int variants[Max], n=0;
    if(r<32 && r!=*slot) variants[n++]=r;
    for(int k=0;k<j;k++){
        int q=s.order[k];
        if(s.root[q]==r && q!=*slot) variants[n++]=q;
    }
    if(!n) return false;
    *slot=variants[pick(n)];
    return true;
}
bool mutation(State& s,bool focused){
    int j=pick(s.count), d=s.order[j], typ=pick(100);
    if(focused) {
        if(typ<35) {
            int ids[Max], n=0;
            for(int k=0;k<s.count;k++) {
                int q=s.order[k], r=s.root[q];
                if(s.ops[q].code==0 && (r==7 || r==11 || r==28)) ids[n++]=k;
            }
            if(!n) return false;
            j=ids[pick(n)];
            int radius=1+pick(2)*12;
            move(s,j,clamp(j+pick(2*radius+1)-radius,0,s.count-1));
            return true;
        }
        if(typ<70) {
            int ids[Max], n=0;
            for(int k=0;k<s.count;k++) {
                int q=s.order[k];
                int a=s.root[s.ops[q].a], b=s.ops[q].b<0?-1:s.root[s.ops[q].b];
                if(a==7 || a==11 || a==28 || b==7 || b==11 || b==28) ids[n++]=k;
            }
            j=ids[pick(n)];
            d=s.order[j];
            auto& o=s.ops[d];
            if(o.b>=0 && (s.root[o.b]==7 || s.root[o.b]==11 || s.root[o.b]==28) && pick(2)) swap(o.a,o.b);
            return reroute(s,d,j);
        }
        j=s.count-1-pick(min(24,s.count));
        d=s.order[j];
    }
    if(typ<45 || focused) {
        int radius=(pick(8) ? 4 : 16);
        move(s,j,clamp(j+pick(2*radius+1)-radius,0,s.count-1));
        return true;
    }
    if(typ<73) return reroute(s,d,j);
    if(typ<91 && s.next<Max) {
        auto& o=s.ops[d];
        int* slot= o.b>=0 && pick(2) ? &o.b : &o.a;
        int src=*slot;
        int q=s.next++;
        s.ops[q]={0,src,-1};
        s.root[q]=s.root[src];
        int k=max(0,j-pick(6));
        move_backward(s.order.begin()+k,s.order.begin()+s.count,s.order.begin()+s.count+1);
        s.order[k]=q; s.count++;
        *slot=q;
        for(int l=j+2;l<s.count;l++) {
            auto& u=s.ops[s.order[l]];
            if(pick(3)==0) {
                if(u.a==src) u.a=q;
                if(u.b==src) u.b=q;
            }
        }
        return true;
    }
    if(s.ops[d].code!=0) return false;
    int src=s.ops[d].a;
    for(int k=j+1;k<s.count;k++) {
        auto& u=s.ops[s.order[k]];
        if(u.a==d) u.a=src;
        if(u.b==d) u.b=src;
    }
    move(s,j,s.count-1);s.count--;
    return true;
}
uint64_t hashState(const State& s) {
    int remap[Max];
    for(int i=0;i<32;i++) remap[i]=i;
    uint64_t h=0xcbf29ce484222325ULL;
    for(int i=0;i<s.count;i++) {
        auto [code,a,b]=s.ops[s.order[i]];
        int x=remap[a],y=b<0?-1:remap[b];
        if(y>=0 && y<x) swap(x,y);
        h ^= ((code*Max+x)*(Max+1)+y+1);
        h *= 0x100000001b3ULL;
        remap[s.order[i]]=32+i;
    }
    return h;
}
void emit(ostream& out,const State& s,int score) {
    out<<score<<' '<<s.count;
    for(int i=0;i<s.count;i++) {
        int d=s.order[i];
        auto [code,a,b]=s.ops[d];
        out<<' '<<code<<' '<<d<<' '<<a<<' '<<b;
    }
    out<<'\n';
}

bool newFork(const State& s,int q,int other) {
    int start=-1,endOther=-1,endQ=-1;
    for(int i=0;i<s.count;i++) {
        int v=s.order[i];
        if(v==q) start=i;
        auto o=s.ops[v];
        if(o.a==q || o.b==q) endQ=i;
        if(o.a==other || o.b==other) endOther=i;
    }
    return start>=0 && endQ>start && endOther>start;
}
void exhaustive(const State& base, int limit, int mode) {
    set<uint64_t> seen;
    int proposals=0, legal=0;
    auto test=[&](const State& s){
        proposals++;
        int v=bound(s,true,limit);
        if(v==invalid) return;
        legal++;
        if(v<=limit && seen.insert(hashState(s)).second) emit(cout,s,v);
    };
    if(mode==4) {
        for(int i=0;i<base.count;i++){
            int d=base.order[i];
            if(base.ops[d].code) continue;
            int r=base.root[d];
            for(int c=max(0,i-8);c<=min(base.count-1,i+8);c++){
                State b=base;
                move(b,i,c);
                for(int j=max(0,min(i,c)-10);j<=min(base.count-1,max(i,c)+15);j++){
                    int a=b.order[j];
                    Op o=b.ops[a];
                    if(!o.code) continue;
                    for(int k=max(0,j-7);k<=min(base.count-1,j+7);k++){
                        if(j==k) continue;
                        State s=b; move(s,j,k);
                        for(int e=0;e<2;e++){
                            int u=e?o.b:o.a;
                            if(u<0 || s.root[u]!=r || u==d) continue;
                            (e?s.ops[a].b:s.ops[a].a)=d;
                            test(s);
                            (e?s.ops[a].b:s.ops[a].a)=u;
                        }
                        // If the direct read was relayed, displace it and reroute to a live sibling.
                        for(int e=0;e<2;e++){
                            int u=e?o.b:o.a;
                            if(u!=d) continue;
                            for(int v=0;v<base.next;v++){
                                if(v==d || s.root[v]!=r) continue;
                                (e?s.ops[a].b:s.ops[a].a)=v;
                                test(s);
                            }
                            (e?s.ops[a].b:s.ops[a].a)=u;
                        }
                    }
                }
            }
        }
        cerr<<"route slides proposals "<<proposals<<" legal "<<legal<<" emitted "<<seen.size()<<'\n';
        return;
    }
    vector<State> frontier{base};
    // Explore every legal single late arithmetic relocation and both fork-capture shifts.
    for(int i=base.count-22;i<base.count;i++) {
        if(!base.ops[base.order[i]].code) continue;
        for(int j=max(base.count-22,i-8);j<=min(base.count-1,i+8);j++) {
            if(i==j) continue;
            State s=base; move(s,i,j);
            if(bound(s,true,limit+4000)<=limit+4000) frontier.push_back(s);
        }
    }
    for(const State& f:frontier) {
        int pos[Max]{};
        for(int i=0;i<f.count;i++) pos[f.order[i]]=i+1;
        if(mode==2) {
            for(int i=0;i<f.count;i++) {
                int v=f.order[i], r=f.root[v];
                if(f.ops[v].code==0 || (r!=7 && r!=11 && r!=28)) {
                    // Allow any primary input or partial sum source, plus existing replicas.
                    vector<int> uses;
                    for(int j=i+1;j<f.count;j++)
                        if(f.ops[f.order[j]].a==v || f.ops[f.order[j]].b==v) uses.push_back(j);
                    if(uses.size()<2 || uses.size()>7) continue;
                    for(int m=1;m<(1<<uses.size())-1;m++){
                        int first=uses[__builtin_ctz(m)];
                        for(int k=max(i+1,first-8);k<=first;k++){
                            State s=f;
                            int newId=s.next++;
                            s.root[newId]=r;
                            s.ops[newId]={0,v,-1};
                            move_backward(s.order.begin()+k,s.order.begin()+s.count,s.order.begin()+s.count+1);
                            s.order[k]=newId; s.count++;
                            for(size_t h=0;h<uses.size();h++) if(m&(1<<h)){
                                auto& o=s.ops[f.order[uses[h]]];
                                if(o.a==v) o.a=newId;
                                if(o.b==v) o.b=newId;
                            }
                            if(newFork(s,newId,v)) test(s);
                        }
                    }
                }
            }
            // Initial input forks have no producer in the instruction list.
            for(int v=0;v<32;v++){
                vector<int> uses;
                for(int j=0;j<f.count;j++)
                    if(f.ops[f.order[j]].a==v || f.ops[f.order[j]].b==v) uses.push_back(j);
                if(uses.size()<2 || uses.size()>7) continue;
                for(int m=1;m<(1<<uses.size())-1;m++){
                    int first=uses[__builtin_ctz(m)];
                    for(int k=max(0,first-10);k<=first;k++){
                        State s=f;
                        int newId=s.next++;
                        s.root[newId]=v;
                        s.ops[newId]={0,v,-1};
                        move_backward(s.order.begin()+k,s.order.begin()+s.count,s.order.begin()+s.count+1);
                        s.order[k]=newId; s.count++;
                        for(size_t h=0;h<uses.size();h++) if(m&(1<<h)){
                            auto& o=s.ops[f.order[uses[h]]];
                            if(o.a==v) o.a=newId;
                            if(o.b==v) o.b=newId;
                        }
                        if(newFork(s,newId,v)) test(s);
                    }
                }
            }
            continue;
        }
        for(int i=0;i<f.count;i++) {
            int id=f.order[i];
            Op o=f.ops[id];
            for(int slot=0;slot<1+(o.b>=0);slot++){
                int src=slot?o.b:o.a, r=f.root[src];
                if(r!=7 && r!=11 && r!=28) continue;
                for(int alt=0;alt<f.next;alt++){
                    if(alt==src || f.root[alt]!=r || alt==id) continue;
                    State s=f;
                    (slot?s.ops[id].b:s.ops[id].a)=alt;
                    for(int j=0;j<f.count;j++){
                        int dest=f.order[j];
                        int destRoot=f.root[dest];
                        if(f.ops[dest].code || (destRoot!=7 && destRoot!=11 && destRoot!=28)) continue;
                        for(int k=max(0,j-5);k<=min(f.count-1,j+5);k++) {
                            State t=s; move(t,j,k);
                            test(t);
                            // Move the competing capture as well, through nearby gap boundaries.
                            for(int l=0;l<t.count;l++){
                                int rival=t.order[l], rr=t.root[rival];
                                if(t.ops[rival].code || rival==dest || (rr!=7 && rr!=11 && rr!=28)) continue;
                                for(int delta:{-3,-2,-1,1,2,3}) {
                                    State u=t; move(u,l,clamp(l+delta,0,u.count-1)); test(u);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    cerr<<"frontier "<<frontier.size()<<" proposals "<<proposals<<" legal "<<legal<<" emitted "<<seen.size()<<'\n';
}

int main(int argc,char** argv){
    ifstream in(argv[1]), pd(argv[2]);
    int loops=stoi(argv[3]), limit=stoi(argv[4]), seed=stoi(argv[5]);
    int mode=stoi(argv[6]);
    bool focused=mode==1;
    rng.seed(seed);
    State base;
    in>>base.count;
    for(int r=0;r<32;r++) base.root[r]=r;
    for(int i=0;i<base.count;i++){
        int d=32+i;
        base.order[i]=d;
        auto& o=base.ops[d];
        in>>o.code>>o.a>>o.b;
        base.root[d]=o.code?d:base.root[o.a];
    }
    base.next+=base.count;
    for(int& v:outs) in>>v;
    int n; pd>>n;
    while(n--){
        Prices p;
        pd>>p.slots;
        for(int k=0;k<(p.slots?p.slots+1:K);k++) for(int t=0;t<T;t++){
            int x;pd>>x;
            p.pref[k+1][t]=p.pref[k][t]+x;
            p.charge+=x*(t==6?144:2*t+1);
        }
        prices.push_back(p);
    }
    int b=bound(base,true);
    cerr<<"base "<<b<<'\n';
    if(mode>=2) { exhaustive(base,limit,mode); return 0; }
    State cur=base;
    int now=b, legal=0, changed=0, emitted=0;
    set<uint64_t> seen;
    seen.insert(hashState(base));
    vector<pair<State,int>> elite{{base,b}};
    for(int i=0;i<loops;i++){
        if(i%240==0) {
            auto& e=elite[pick(elite.size())]; cur=e.first; now=e.second;
            if(pick(4)==0) {cur=base;now=b;}
        }
        State alt=cur;
        int moves=1+pick(focused?3:4);
        bool any=false;
        for(int k=0;k<moves;k++) any|=mutation(alt,focused);
        if(!any) continue;
        changed++;
        int temp=(i/240)%5;
        int cap=max(limit,now+1000*(temp+2));
        int value=bound(alt,true,cap);
        if(value==invalid) continue;
        legal++;
        if(value<=limit) {
            auto key=hashState(alt);
            if(seen.insert(key).second) {
                emit(cout,alt,value);
                emitted++;
                if(i%7==0 && value<=b+1000) {
                    if(elite.size()<300) elite.emplace_back(alt,value);
                    else elite[pick(elite.size())]={alt,value};
                }
            }
        }
        if(value<=now || (value<=cap && pick(1000)<int(1000*exp((now-value)/(400.+500.*temp))))) {
            cur=alt;
            now=value;
        }
    }
    cerr<<"proposals "<<changed<<" legal "<<legal<<" emitted "<<emitted<<'\n';
}
