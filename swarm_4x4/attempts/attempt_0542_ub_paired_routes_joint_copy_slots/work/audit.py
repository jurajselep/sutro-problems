"""Verify a saved route, the physical slot transfer, and its fixed-trace minimum."""
import argparse
import ast
from probe import *

def audit(path,recipe):
    ir=path.read_text()
    r=ast.literal_eval(recipe.read_text())
    seed=Path(r['seed']).read_text()
    p,old=ea.parse_ir_to_ssa(seed)
    q,loc=ea.parse_ir_to_ssa(ir)
    raw=[ea.SSAOp(k,v,s) for v,k,s in r['schedule']]
    assert valid(raw,p.outputs)==q
    assert ea.verify_and_score_ir(seed)==665
    assert ea.verify_and_score_ir(ir)==r['score']
    b,e=lives(p.ops,p.outputs)
    birth,end=lives(raw,p.outputs)
    x,y=r['pair']
    assert max(b[x],b[y])<min(e[x],e[y])
    root,uses=graph(p)
    assert root[x]==root[y]==r['root']
    merge=max(e[x]-b[x],e[y]-b[y])-(end[x]-birth[x])
    assert merge==r['shrink'] and merge>0 and y not in birth
    assert r['picks']
    readers={v for v,_ in uses[x]+uses[y]}-{x,y}
    assert set(r['picks'])<=readers
    ids={**{v:v for v in range(32)},**{o.dest:i for i,o in enumerate(raw,32)}}
    newroots,_=graph(q)
    assert newroots[ids[x]]==root[x]
    replacement={o.dest:o.srcs for o in raw}
    for v in readers:
        source=next(i for i in replacement[v] if newroots[ids[i]]==root[x])
        assert (source==x)==(v in r['picks'])
    competitor,slot=r['hits'][0]
    assert loc[ids[competitor]]==slot==old[r['cheap']]
    aligned=[(v,b[v]-1,birth[v]-1) for v in birth if v>=32 and v!=x
             and b[r['cheap']]<b[v]<=e[r['cheap']]
             and birth[competitor]<birth[v]<=end[competitor]]
    ordinal=list(range(max(b[r["cheap"]],birth[competitor]),min(e[r["cheap"]],end[competitor])))
    assert aligned or ordinal
    print('seed and new merge', [(v,old[v],b[v],e[v]) for v in (x,y)], (x,loc[ids[x]],birth[x],end[x]))
    print('semantic names',ea.decompile_semantics(p)[root[x]],ea.decompile_semantics(p)[competitor])
    print('merged consumers',r['picks'],'bypass',readers-set(r['picks']))
    print('competitor',competitor,slot,(b[competitor],e[competitor]),(birth[competitor],end[competitor]),'aligned event cuts',aligned,'aligned ordinal cuts',ordinal)
    for name,program,layout in [('seed',p,old),('candidate',q,loc)]:
        costs=Counter()
        for o in program.ops:
            costs[o.code]+=sum(ea.addr_cost(layout[v]) for v in o.srcs)
        costs['exit']=sum(ea.addr_cost(layout[v]) for v in program.outputs)
        print(name,dict(costs),sum(costs.values()))
    peak=ea.extract_liveness_and_cliques(q)[-1]
    cap=max(8,(peak+2)//2)
    allocate.__globals__['TIER_CAPS_8']=[2*t-1 for t in range(1,cap+1)]
    for levels in (8,cap):
        for eligible in ((ids[competitor],),()):
            assignment,score,exact=allocate(q,max_tier=levels,eligible=eligible,
                    eligible_tier=ea.addr_cost(slot),time_limit=10)
            assert assignment and exact
            print('exact minimum',score,'tier cap',levels,'competing value fixed',bool(eligible),'peak',peak)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('ir',type=Path)
    p.add_argument('recipe',type=Path)
    a=p.parse_args()
    audit(a.ir,a.recipe)
