#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <vector>

using namespace std;
constexpr int N=180,T=420, K=7, O=16;
using Tree=array<array<int,2>,3>;
struct Value {int birth,end,tier,reads;};
struct Schedule {
    array<Value,N> vals{};
    array<int,O> trees{};
};
struct Search {
    mt19937 rng;
    int n, horizon;
    array<Tree,15> tree;
    array<array<int,7>,O> rows;
    array<int,T> busy{};
    array<array<int,T>,K+1> load{};
    array<int,N> output{};
    Schedule control,current;
    int cost=0, excess=0, area=0;
    int best_changed=9999, most_changes=0;
    uint64_t trials=0, accepted=0, seen_changed=0;
    string prefix;

    explicit Search(int seed, string path):rng(seed),prefix(std::move(path)) {}
    int draw(int n) {return rng()%n;}
    double uniform() {return (rng()+.5)/4294967296.;}

    void update(int v, const Value& other, int direction) {
        int tier=other.tier;
        int cap=2*tier-1;
        for(int j=other.birth;j<other.end;j++){
            int& count=load[tier][j];
            if(direction==1) excess+=(count>=cap);
            else excess-=(count>cap);
            count+=direction;
        }
        cost+=direction*tier*other.reads;
        if(output[v]>=0 && other.end<horizon)
            area+=direction*(other.end-other.birth);
    }

    void read(istream& in) {
        in>>n>>horizon;
        assert(n<=N && horizon<=T);
        for(auto &t:tree) for(auto &a:t) for(auto &x:a) in>>x;
        output.fill(-1);
        for(int c=0;c<O;c++){
            in>>control.trees[c];
            for(int& v:rows[c]){in>>v;output[v]=c;}
        }
        for(int v=0;v<n;v++){
            auto &a=control.vals[v];
            in>>a.birth>>a.end>>a.tier>>a.reads;
        }
        reset(control);
        assert(excess==0);
    }

    void reset(const Schedule& state) {
        current=state;
        busy.fill(0);
        for(auto &at:load)at.fill(0);
        cost=excess=area=0;
        for(int v=0;v<n;v++){
            update(v,current.vals[v],1);
            busy[current.vals[v].birth]++;
        }
    }

    void write() {
        ofstream f(prefix+".tmp");
        f<<cost<<' '<<area<<'\n';
        for(int t:current.trees)f<<t<<' ';
        f<<'\n';
        for(int v=0;v<n;v++)f<<current.vals[v].birth<<' '<<current.vals[v].tier<<'\n';
        f.close();
        rename((prefix+".tmp").c_str(),(prefix+".state").c_str());
    }

    bool acceptable(int old_cost,int old_excess,int old_area,double temp,double penalty) {
        double diff=cost-old_cost+penalty*(excess-old_excess)+0.003*(area-old_area);
        return diff<=0 || uniform()<exp(-diff/temp);
    }

    bool recolor(double temp,double penalty) {
        int a=draw(n);
        int b=-1;
        int t=current.vals[a].tier;
        int u=draw(100)<75 ? clamp(t+(draw(2)?1:-1),1,K) : 1+draw(K);
        if(draw(100)<69){
            b=draw(n);
            if(b==a)return false;
            u=current.vals[b].tier;
        }
        if(t==u)return false;
        int old_cost=cost,old_excess=excess,old_area=area;
        auto x=current.vals[a],y=x;
        y.tier=u;
        if(b>=0) {
            auto q=current.vals[b],r=q;
            r.tier=t;
            update(a,x,-1); update(b,q,-1);
            update(a,y,1); update(b,r,1);
            if(acceptable(old_cost,old_excess,old_area,temp,penalty)){
                current.vals[a]=y; current.vals[b]=r;
                return true;
            }
            update(a,y,-1);update(b,r,-1);
            update(a,x,1);update(b,q,1);
            return false;
        }
        update(a,x,-1);update(a,y,1);
        if(acceptable(old_cost,old_excess,old_area,temp,penalty)){
            current.vals[a]=y;
            return true;
        }
        update(a,y,-1);update(a,x,1);
        return false;
    }

    // Select the nearest unused slot on or after the proposed time.
    int free_time(int target, int earliest, int latest) {
        target=clamp(target,earliest,latest);
        for(int d=0;d<=latest-earliest;d++){
            if(target-d>=earliest && !busy[target-d])return target-d;
            if(target+d<=latest && !busy[target+d])return target+d;
        }
        return -1;
    }

    bool retime(double temp,double penalty) {
        int c=draw(O),old_tree=current.trees[c];
        int new_tree=draw(100)<42 ? draw(15) : old_tree;
        int chosen=draw(3);
        auto& row=rows[c];
        array<Value,7> past, next;
        for(int j=0;j<7;j++)past[j]=next[j]=current.vals[row[j]];
        for(int j=4;j<7;j++)busy[past[j].birth]--;
        int assigned=4;
        bool valid=true;
        for(int j=4;j<7;j++){
            auto [a,b]=tree[new_tree][j-4];
            int lb=max(next[a].birth,next[b].birth)+1;
            int ub=horizon-(7-j);
            int target=past[j].birth;
            if(draw(100)<15 && (new_tree!=old_tree || j-4==chosen))target=lb+draw(9);
            else if(j-4==chosen)target+=draw(100)<82 ? draw(13)-6 : draw(81)-40;
            if(lb>ub){valid=false;break;}
            int time=free_time(target,lb,ub);
            if(time<0){valid=false;break;}
            next[j].birth=time;
            next[a].end=next[b].end=time;
            busy[time]++;
            assigned++;
        }
        bool same=(new_tree==old_tree);
        for(int j=4;j<7;j++)same &= next[j].birth==past[j].birth;
        if(valid && !same){
            int old_cost=cost,old_excess=excess,old_area=area;
            // A short retiming plus a tier swap can pass a saturated cut.
            if(draw(100)<38) {
                int j=draw(7), k=draw(6);
                if(k>=j)k++;
                swap(next[j].tier,next[k].tier);
            }
            for(int j=0;j<7;j++)update(row[j],past[j],-1);
            for(int j=0;j<7;j++)update(row[j],next[j],1);
            if(acceptable(old_cost,old_excess,old_area,temp,penalty)){
                for(int j=0;j<7;j++)current.vals[row[j]]=next[j];
                current.trees[c]=new_tree;
                return true;
            }
            for(int j=0;j<7;j++)update(row[j],next[j],-1);
            for(int j=0;j<7;j++)update(row[j],past[j],1);
        }
        for(int j=4;j<assigned;j++)busy[next[j].birth]--;
        for(int j=4;j<7;j++)busy[past[j].birth]++;
        return false;
    }

    bool fits(const Value& v, int t) const {
        int cap=2*t-1;
        for (int x=v.birth;x<v.end;x++)
            if(load[t][x]>=cap)return false;
        return true;
    }

    // Rebuild two outputs together, then branch on tiers of just their values.
    bool pair_patch(double temp, double penalty) {
        if(excess)return false;
        int first=draw(O);
        int axis=draw(3);
        int second=axis==0 ? (first/4*4+draw(4)) :
                   axis==1 ? (first%4+4*draw(4)) :
                             ((first/8)*8+draw(8));
        if(first==second)return false;
        array<int,2> cs{first,second};
        array<int,2> new_tree{current.trees[first],current.trees[second]};
        new_tree[0]=draw(15);
        if(draw(4)!=0)new_tree[1]=draw(15);
        array<int,14> ids{};
        array<Value,14> past{}, next{};
        for(int k=0;k<14;k++){
            int v=ids[k]=rows[cs[k/7]][k%7];
            past[k]=next[k]=current.vals[v];
            if(k%7>=4)busy[past[k].birth]--;
        }

        vector<int> assigned;
        auto rollback=[&] {
            for(int k:assigned)busy[next[k].birth]--;
            for(int k=0;k<14;k++)if(k%7>=4)busy[past[k].birth]++;
        };
        // Alternate which output can claim a timestamp first.
        int phase=draw(2);
        for(int j=4;j<7;j++){
            for(int p=0;p<2;p++){
                int i=(p+phase)%2, k=7*i;
                auto [a,b]=tree[new_tree[i]][j-4];
                int earliest=max(next[k+a].birth,next[k+b].birth)+1;
                int latest=horizon-(7-j);
                if(earliest>latest){rollback();return false;}
                int aim=past[k+j].birth+draw(17)-8;
                if(draw(5)==0)aim=earliest+draw(17);
                int t=free_time(aim,earliest,latest);
                if(t<0){rollback();return false;}
                next[k+j].birth=t;
                next[k+a].end=next[k+b].end=t;
                busy[t]++;
                assigned.push_back(k+j);
            }
        }

        int old_cost=cost,old_area=area;
        for(int k=0;k<14;k++)update(ids[k],past[k],-1);
        int remaining=old_cost-cost+(draw(4)==0?1:0);
        array<int,14> rank{}, bits{}, cheapest{};
        for(int k=0;k<14;k++){
            rank[k]=k;
            for(int t=1;t<=K;t++)if(fits(next[k],t))bits[k]|=1<<t;
            cheapest[k]=bits[k]?__builtin_ctz(unsigned(bits[k])):20;
        }
        sort(rank.begin(),rank.end(),[&](int a,int b){
            auto priority=[&](int k){
                return pair{__builtin_popcount(unsigned(bits[k])),next[k].birth-next[k].end};
            };
            return priority(a)<priority(b);
        });
        array<int,15> floor{};
        for(int k=13;k>=0;k--)floor[k]=floor[k+1]+cheapest[rank[k]];
        int nodes=0;
        auto assign=[&](auto&& self,int k,int budget)->bool {
            if(floor[k]>budget || ++nodes>180)return false;
            if(k==14)return true;
            int x=rank[k], v=ids[x];
            for(int t=1;t<=K && t+floor[k+1]<=budget;t++){
                if(!(bits[x]&(1<<t)) || !fits(next[x],t))continue;
                next[x].tier=t;
                update(v,next[x],1);
                if(self(self,k+1,budget-t))return true;
                update(v,next[x],-1);
            }
            return false;
        };
        bool placed=assign(assign,0,remaining);
        if(placed && acceptable(old_cost,0,old_area,temp,penalty)){
            for(int k=0;k<14;k++)current.vals[ids[k]]=next[k];
            current.trees[first]=new_tree[0];
            current.trees[second]=new_tree[1];
            return true;
        }
        if(placed)for(int k=0;k<14;k++)update(ids[k],next[k],-1);
        for(int k=0;k<14;k++)update(ids[k],past[k],1);
        rollback();
        return false;
    }

    void run(int cycles,int steps) {
        vector<Schedule> pool{control};
        int control_cost=cost;
        for(int cycle=0;cycle<cycles;cycle++){
            reset(pool[draw(pool.size())]);
            double top=0.22+0.10*(cycle%9);
            for(int step=0;step<steps;step++){
                double fraction=double(step)/steps;
                double temp=top*(1-fraction)+.045;
                double penalty=.37+fraction*.65;
                trials++;
                int kind=draw(100);
#ifdef PAIR_PATCH
                if(!(kind<13 ? pair_patch(temp,penalty) :
                     kind<65 ? retime(temp,penalty) : recolor(temp,penalty)))continue;
#else
                if(!(kind<65 ? retime(temp,penalty) : recolor(temp,penalty)))continue;
#endif
                accepted++;
                if(excess || cost>control_cost+2)continue;
                int changed=0;
                for(int c=0;c<O;c++)changed+=(current.trees[c]!=control.trees[c]);
                if(changed){
                    seen_changed++;
                    if(cost<best_changed || (cost==best_changed && changed>most_changes)){
                        best_changed=cost;most_changes=changed;
                        cout<<"witness "<<cost<<" changed "<<changed<<" area "<<area<<" step "<<trials<<endl;
                        write();
                    }
                }
                if(cost<=control_cost && draw(170)==0) {
                    if(pool.size()<24)pool.push_back(current);
                    else pool[1+draw(pool.size()-1)]=current;
                }
                if(cost<control_cost && cost<=664 && changed)return;
            }
        }
        cout<<"done "<<trials<<" accepted "<<accepted<<" feasible_changed "<<seen_changed<<endl;
    }
};

int main(int argc,char** argv){
    if(argc!=5)return 1;
    Search solver(stoi(argv[1]),argv[4]);
    solver.read(cin);
    solver.run(stoi(argv[2]),stoi(argv[3]));
}
