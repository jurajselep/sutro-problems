#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <random>
#include <unordered_set>
#include <unordered_map>
#include <vector>
using namespace std;
using U=uint64_t;
struct Action { int code,x,y,d,t; };
struct Link { int parent; Action a; };
struct State {
    U remaining, hash=0;
    array<uint8_t,32> lin{};
    array<uint8_t,64> quad{};
    array<uint8_t,8> occ{};
    int g, pr=0, parent=0, copies=0;
    Action action{};
    int adds=0, extras=0, late=0, exits=50, nremaining=0;
    array<uint8_t,8> filled{};
    int contribution(int i,int t,int count) const {
        return t ? min(count*(t-1),t) : 0;
    }
};
U masks[32], keys[288][8];
int aa[64],bb[64], dd[64];
int goal, variant, width, dests, copyRounds;
vector<Link> path;
int order[4], panelMode=0, limitFinal=45;
U panelMasks[4];
bool lessState(const State& a,const State& b) {
    if(a.pr!=b.pr)return a.pr<b.pr;
    if(a.g!=b.g)return a.g<b.g;
    return a.hash<b.hash;
}
struct Collector {
    vector<State> records;
    int worst=10000000;
    void offer(const State& s){
        if(s.pr>worst) return;
        records.push_back(s);
        if(records.size()>=size_t(width)*15){
            auto pivot=records.begin()+width*10;
            nth_element(records.begin(),pivot,records.end(),lessState);
            worst=pivot->pr;
            records.resize(width*10);
        }
    }
};
int tag(int c,int m){return 32+16*c+m;}
int tier(int q){return q&7;}
void evaluateOutput(State& s, int c, int sign){
    int fragments=0,premium=0,high=0;
    int missing=popcount((s.remaining>>(4*c))&15);
    for(int k=0;k<4;k++){
        int q=s.quad[4*c+k];
        if(!q)continue;
        if(q/8==15)return;
        fragments++;
        premium+=tier(q)-1;
        high+=tier(q)>1;
    }
    int need=fragments+missing-1;
    s.adds+=sign*(need*3+premium-min(need,high));
    if(!missing)s.late+=sign*fragments;
}
void evaluateExit(State& s){
    int left=16-s.occ[0];
    int cost=0;
    for(int t=1;t<=7;t++){
        int take=min(left,2*t-1-s.filled[t]);
        left-=take;
        cost+=(take+s.filled[t])*t;
    }
    s.exits=cost;
}
int rankState(const State& s){
    int m=s.nremaining, late=s.late;
    int h=s.adds+s.exits+2*m+max(m,s.extras);
    int bound=s.g+h;
    if(bound>goal)return 10000000;
    int bias=0;
    if(variant%4==0)bias=3*(s.occ[1]+s.occ[2])+late;
    if(variant%4==1)bias=6*s.occ[1]+3*s.occ[2]+2*late;
    if(variant%4==2)bias=-late+2*s.occ[1];
    if(variant%4==3)bias=2*(s.occ[1]+s.occ[2])+3*late;
    if(variant>=8) {
        int open=0;
        for(int k=0;k<4;k++)
            for(int j=0;j<4;j++){
                int cnt=popcount((s.remaining>>(4*j+k))&0x111100001111ULL);
                open+=cnt;
            }
        bias+=variant%2 ? 2*s.nremaining : -2*s.nremaining;
        if(variant>=12)bias+=4*open;
    }
    return bound*32+bias+((s.hash>>(variant%20))&7);
}
void lin(State& s,int i,int t){
    int old=s.lin[i];
    if(old){s.occ[old]--; s.hash^=keys[i][old];}
    s.lin[i]=t;
    if(t){s.occ[t]++; s.hash^=keys[i][t];}
}
void quad(State& s,int p,int q){
    int old=s.quad[p];
    if(old){
        s.occ[tier(old)]--; s.hash^=keys[tag(p/4,old/8)][tier(old)];
        if(old/8==15){s.occ[0]--;s.filled[tier(old)]--;evaluateExit(s);}
    }
    s.quad[p]=q;
    if(q){
        s.occ[tier(q)]++; s.hash^=keys[tag(p/4,q/8)][tier(q)];
        if(q/8==15){s.occ[0]++;s.filled[tier(q)]++;evaluateExit(s);}
    }
}
void offer(Collector& out,State& s,Action action){
    s.action=action;
    s.pr=rankState(s);
    if(s.pr<10000000)out.offer(s);
}
void arith(const State& s,Collector& out){
    U rem=s.remaining;
    if(panelMode) {
        int count=0;
        U allowed=0;
        for(int col:order){
            U still=panelMasks[col]&rem;
            if(still){
                allowed|=still;
                if(++count==panelMode)break;
            }
        }
        rem=allowed;
    }
    while(rem){
        int p=countr_zero(rem);
        U bit=U(1)<<p;
        rem^=bit;
        int a=aa[p], b=bb[p];
        State n=s;
        n.g+=s.lin[a]+s.lin[b];
        evaluateOutput(n,p/4,-1);
        n.remaining^=bit;
        n.nremaining--;
        for(int i:{a,b}){
            int k=popcount(n.remaining&masks[i]);
            int t=n.lin[i];
            n.extras+=n.contribution(i,t,k)-n.contribution(i,t,k+1);
        }
        if(!(n.remaining&masks[a]))lin(n,a,0);
        if(!(n.remaining&masks[b]))lin(n,b,0);
        int tried=0;
        for(int t=1;t<=7;t++)if(n.occ[t]<2*t-1){
            quad(n,p,(1<<(p%4))*8+t);
            evaluateOutput(n,p/4,1);
            offer(out,n,{0,a,b,dd[p],t});
            evaluateOutput(n,p/4,-1);
            quad(n,p,0);
            if(++tried==dests)break;
        }
    }
    for(int c=0;c<16;c++)for(int i=4*c;i<4*c+3;i++)if(int x=s.quad[i]){
        for(int j=i+1;j<4*c+4;j++)if(int y=s.quad[j]){
            State n=s;
            n.g+=tier(x)+tier(y);
            evaluateOutput(n,c,-1);
            quad(n,i,0); quad(n,j,0);
            int m=x/8|y/8, tried=0;
            for(int t=1;t<=7;t++)if(n.occ[t]<2*t-1){
                quad(n,i,m*8+t);
                evaluateOutput(n,c,1);
                offer(out,n,{1,tag(c,x/8),tag(c,y/8),tag(c,m),t});
                evaluateOutput(n,c,-1);
                quad(n,i,0);
                if(++tried==dests && m!=15)break;
            }
        }
    }
}
void copies(const State& s,Collector& out){
    if(s.copies>=8)return;
    if(path[s.parent].a.code==2 && s.copies>0 && copyRounds==1)return;
    for(int i=0;i<32;i++)if(int x=s.lin[i]){
        int uses=popcount(s.remaining&masks[i]);
        for(int t=1;t<=7;t++)if(t!=x && s.occ[t]<2*t-1){
            if(t>x && (variant<4 || x>2 || t>x+2))continue;
            if(t<x && uses*(x-t)<x && !(variant>=4 && t==1 && uses>=2))continue;
            if(s.copies && path[s.parent].a.code==2 && path[s.parent].a.x==i) continue;
            State n=s;
            n.g+=x;
            n.copies++;
            n.extras+=n.contribution(i,t,uses)-n.contribution(i,x,uses);
            lin(n,i,t);
            offer(out,n,{2,i,-1,i,t});
        }
    }
}
void select(vector<State>& v,int w){
    if(v.size()>size_t(w*10)){
        nth_element(v.begin(),v.begin()+w*10,v.end(),[](const auto& a,const auto& b){
            if(a.pr!=b.pr)return a.pr<b.pr;
            if(a.g!=b.g)return a.g<b.g;
            return a.hash<b.hash;
        });
        v.resize(w*10);
    }
    sort(v.begin(),v.end(),[](const auto& a,const auto& b){
        if(a.pr!=b.pr)return a.pr<b.pr;
        if(a.g!=b.g)return a.g<b.g;
        return a.hash<b.hash;
    });
}
vector<State> prune(vector<State>& v,int w){
    select(v,w);
    unordered_set<U> seen;
    vector<State> result;
    unordered_map<U,int> coverage;
    int quota=max(w/26,4);
    result.reserve(w);
    for(auto& s:v)if(seen.insert(s.hash).second){
        U groups=s.remaining;
        unsigned staged=0;
        if(s.remaining) {
            for(int i=0;i<32;i++) if(s.lin[i] && s.lin[i]<=3) staged|=1u<<i;
            groups^=U(staged)*0x9e3779b97f4a7c15ULL;
            if(++coverage[groups]>quota) continue;
        }
        path.push_back({s.parent,s.action});
        s.parent=path.size()-1;
        result.push_back(s);
        if(result.size()==size_t(w))break;
    }
    return result;
}
int main(int argc,char** argv){
    width=atoi(argv[1]); goal=atoi(argv[2]); variant=atoi(argv[3]); dests=atoi(argv[4]); copyRounds=atoi(argv[5]);
    if(argc>6){
        panelMode=atoi(argv[6]);
        for(int j=0;j<4;j++)order[j]=argv[7][j]-'0';
    }
    mt19937_64 rng(42);
    for(auto& a:keys)for(auto& k:a)k=rng();
    State initial; int count;
    cin>>initial.g>>initial.remaining>>count;
    for(int p=0;p<64;p++){
        int c=p/4,k=p%4;
        aa[p]=c/4*4+k; bb[p]=16+k*4+c%4; dd[p]=tag(c,1<<k);
        panelMasks[c%4]|=U(1)<<p;
        masks[aa[p]]|=U(1)<<p; masks[bb[p]]|=U(1)<<p;
    }
    int arithmetic=2*popcount(initial.remaining)-16;
    while(count--){
        int id,t; cin>>id>>t;
        if(id<32)lin(initial,id,t);
        else{
            int c=(id-32)/16,m=(id-32)%16;
            quad(initial,4*c+countr_zero(unsigned(m)),m*8+t);
            arithmetic++;
        }
    }
    initial.nremaining=popcount(initial.remaining);
    for(int c=0;c<16;c++)evaluateOutput(initial,c,1);
    for(int i=0;i<32;i++)initial.extras+=initial.contribution(i,initial.lin[i],popcount(initial.remaining&masks[i]));
    path.push_back({-1,{-1,-1,-1,-1,-1}});
    vector<State> layer{initial};
    for(int i=0;i<arithmetic;i++){
        Collector next;
        for(const auto& s:layer)arith(s,next);
        for(int j=0;j<copyRounds;j++){
            Collector staged;
            for(const auto& s:layer)copies(s,staged);
            layer=prune(staged.records,width);
            for(const auto& s:layer)arith(s,next);
            if(layer.empty())break;
        }
        cerr<<i+1<<'/'<<arithmetic<<" generated "<<next.records.size();
        layer=prune(next.records,width);
        cerr<<" retained "<<layer.size();
        if(!layer.empty())cerr<<" lb "<<layer[0].pr/32;
        cerr<<'\n';
        if(layer.empty())break;
    }
    int n=0;
    for(const auto& s:layer){
        if(s.occ[0]!=16)continue;
        int cost=s.g;
        for(auto q:s.quad)cost+=tier(q);
        vector<Action> actions;
        for(int i=s.parent; i>0; i=path[i].parent)actions.push_back(path[i].a);
        cout<<cost;
        for(auto it=actions.rbegin();it!=actions.rend();it++)
            cout<<' '<<it->code<<' '<<it->x<<' '<<it->y<<' '<<it->d<<' '<<it->t;
        cout<<'\n';
        if(++n==limitFinal)break;
    }
}
