import sys
from pathlib import Path
sys.path.insert(0,str(next(Path('..').glob('attempt_0253*/work')).resolve()))
from probe import tiles
from search import *

def route(old,new,priorities,bias=0,canonical=True):
    owner=dict(enumerate(range(32)))
    routes={i:[i] for i in range(32)}
    future={}
    for op in old:
        for src in op.srcs:
            future[src]=op.dest
        if op.code=='copy' and op.srcs[0] in owner:
            owner[op.dest]=owner[op.srcs[0]]
    pending={op.dest:op for op in new}
    result=[]
    def emit(v,pos):
        if v not in pending:
            return
        op=pending.pop(v)
        for s in op.srcs:
            emit(s,pos)
        def choose(s):
            return max(routes[s],key=lambda r: (future.get(r,-100)>=pos, r if bias>=0 else -r)) if s<32 else s
        result.append(SSAOp(op.code,v,tuple(map(choose,op.srcs))))
    order=sorted(priorities,key=priorities.get)
    i=0
    for op in old:
        while i<len(order) and priorities[order[i]]<=op.dest:
            emit(order[i],op.dest)
            i+=1
        for s in op.srcs:
            emit(s,op.dest)
        result.append(op)
        if op.code=='copy' and op.dest in owner:
            routes[owner[op.dest]].append(op.dest)
    for v in order:
        emit(v,1000)
    return canonicalize_ssa(SSAProgram(result,base.outputs)) if canonical else result

if __name__=='__main__':
    tile=tiles[0]
    old,new,_=prepare(tile,(0,0,0),'winograd')
    # Forward placement around the native tile multiplications.
    native_products=sorted(s for v in tile[3] for s in base.ops[v-32].srcs)
    priority=dict(zip((o.dest for o in new if o.code=='mul'),native_products))
    priority.update(zip(tile[3],tile[3]))
    for op in reversed(new):
        for s in op.srcs:
            priority[s]=min(priority.get(s,1000),priority[op.dest]-.05)
    ir,cost,exact=measure(route(old,new,{o.dest:priority[o.dest] for o in new}),limit=8)
    assert ir and exact
    Path('work/first.ir').write_text(ir)
    Path('candidate/best_4x4.ir').write_text(ir)
    print(tile,cost,breakdown(ir),breakdown(Path('work/incumbent.ir').read_text()))
    Path('work/REPORT.md').write_text(f"""RESULT       First fully scored one-tile probe costs {cost} versus 665, a net increase of {cost-665}. Multiplication count falls from 64 to 63.
CHANGE       Replace the shortest-span closed tile {tile[:3]} with Winograd's seven-product identity. Anchor its multiplications at the removed classical product positions and pull linear dependencies to their first scheduled use. Route reads through live exterior input replicas.
CHECKS       Exact tier allocation and the canonical full-program symbolic score agree at {cost}.
DID NOT WORK Product-position anchoring produced {cost} and did not recover the incumbent read cost.
RISKS       Exact allocation certifies this fixed order only. Independent and Lean checks are pending.
NEXT LEVER   Resynthesize the signed operand forms and sweep their placement against the exterior trace.
""")
