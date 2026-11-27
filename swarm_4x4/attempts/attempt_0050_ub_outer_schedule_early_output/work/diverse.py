from pathlib import Path
p=Path('work/panel.cpp').read_text().replace('#include <unordered_set>','#include <unordered_set>\n#include <unordered_map>')
p=p.replace('    vector<State> result;','''    vector<State> result;
    unordered_map<U,int> coverage;
    int quota=max(w/26,4);''')
p=p.replace('    for(auto& s:v)if(seen.insert(s.hash).second){','''    for(auto& s:v)if(seen.insert(s.hash).second){
        U groups=s.remaining;
        unsigned staged=0;
        if(s.remaining) {
            for(int i=0;i<32;i++) if(s.lin[i] && s.lin[i]<=3) staged|=1u<<i;
            groups^=U(staged)*0x9e3779b97f4a7c15ULL;
            if(++coverage[groups]>quota) continue;
        }''')
p=p.replace('if(v.size()>size_t(w*4))','if(v.size()>size_t(w*10))').replace('v.begin()+w*4','v.begin()+w*10').replace('v.resize(w*4)','v.resize(w*10)').replace('size_t(width)*7','size_t(width)*15').replace('records.begin()+width*4','records.begin()+width*10').replace('records.resize(width*4)','records.resize(width*10)')
Path('work/diverse.cpp').write_text(p)
