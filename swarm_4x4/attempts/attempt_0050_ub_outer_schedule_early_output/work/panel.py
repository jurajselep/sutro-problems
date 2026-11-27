from pathlib import Path
p=Path('work/beam_fast.cpp').read_text()
p=p.replace('vector<Link> path;','''vector<Link> path;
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
        if(records.size()>=size_t(width)*7){
            auto pivot=records.begin()+width*4;
            nth_element(records.begin(),pivot,records.end(),lessState);
            worst=pivot->pr;
            records.resize(width*4);
        }
    }
};''')
p=p.replace('vector<State>& out','Collector& out').replace('out.push_back(s);','out.offer(s);')
p=p.replace('    U rem=s.remaining;', '''    U rem=s.remaining;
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
    }''')
p=p.replace('    mt19937_64 rng(42);','''    if(argc>6){
        panelMode=atoi(argv[6]);
        for(int j=0;j<4;j++)order[j]=argv[7][j]-'0';
    }
    mt19937_64 rng(42);''')
p=p.replace('masks[aa[p]]|=U(1)<<p;', 'panelMasks[c%4]|=U(1)<<p;\n        masks[aa[p]]|=U(1)<<p;')
p=p.replace('vector<State> next;', 'Collector next;').replace('vector<State> staged;', 'Collector staged;')
p=p.replace('prune(staged,width)','prune(staged.records,width)').replace('prune(next,width)','prune(next.records,width)').replace('<<next.size()', '<<next.records.size()')
p=p.replace('if(++n==350)', 'if(++n==limitFinal)')
Path('work/panel.cpp').write_text(p)
