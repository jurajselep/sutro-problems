from pathlib import Path
p=Path('work/beam.cpp').read_text()
p=p.replace('Action action{};', '''Action action{};
    int adds=0, extras=0, late=0, exits=50, nremaining=0;
    array<uint8_t,8> filled{};
    int contribution(int i,int t,int count) const {
        return t ? min(count*(t-1),t) : 0;
    }''')
start=p.index('int rankState(')
end=p.index('    int bound=s.g+h;',start)
p=p[:start]+'''void evaluateOutput(State& s, int c, int sign){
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
'''+p[end:]
p=p.replace('if(old/8==15)s.occ[0]--;','if(old/8==15){s.occ[0]--;s.filled[tier(old)]--;evaluateExit(s);}')
p=p.replace('if(q/8==15)s.occ[0]++;','if(q/8==15){s.occ[0]++;s.filled[tier(q)]++;evaluateExit(s);}')
p=p.replace('n.remaining^=bit;', '''evaluateOutput(n,p/4,-1);
        n.remaining^=bit;
        n.nremaining--;
        for(int i:{a,b}){
            int k=popcount(n.remaining&masks[i]);
            int t=n.lin[i];
            n.extras+=n.contribution(i,t,k)-n.contribution(i,t,k+1);
        }''')
p=p.replace('offer(out,n,{0,a,b,dd[p],t});','evaluateOutput(n,p/4,1);\n            offer(out,n,{0,a,b,dd[p],t});\n            evaluateOutput(n,p/4,-1);')
p=p.replace('n.g+=tier(x)+tier(y);','n.g+=tier(x)+tier(y);\n            evaluateOutput(n,c,-1);')
p=p.replace('offer(out,n,{1,tag(c,x/8),tag(c,y/8),tag(c,m),t});','evaluateOutput(n,c,1);\n                offer(out,n,{1,tag(c,x/8),tag(c,y/8),tag(c,m),t});\n                evaluateOutput(n,c,-1);')
p=p.replace('n.copies++;','n.copies++;\n            n.extras+=n.contribution(i,t,uses)-n.contribution(i,x,uses);')
p=p.replace('path.push_back({-1,','''initial.nremaining=popcount(initial.remaining);
    for(int c=0;c<16;c++)evaluateOutput(initial,c,1);
    for(int i=0;i<32;i++)initial.extras+=initial.contribution(i,initial.lin[i],popcount(initial.remaining&masks[i]));
    path.push_back({-1,''')
p=p.replace('if(variant%4==3)bias=2*(s.occ[1]+s.occ[2])+3*late;','''if(variant%4==3)bias=2*(s.occ[1]+s.occ[2])+3*late;
    if(variant>=8) {
        int open=0;
        for(int k=0;k<4;k++)
            for(int j=0;j<4;j++){
                int cnt=popcount((s.remaining>>(4*j+k))&0x111100001111ULL);
                open+=cnt;
            }
        bias+=variant%2 ? 2*s.nremaining : -2*s.nremaining;
        if(variant>=12)bias+=4*open;
    }''')
# Give the rank priority over cost for choosing at most one member of a repeated state.
p=p.replace('return a.pr < b.pr;', '''if(a.pr!=b.pr)return a.pr<b.pr;
            if(a.g!=b.g)return a.g<b.g;
            return a.hash<b.hash;''')
Path('work/beam_fast.cpp').write_text(p)
