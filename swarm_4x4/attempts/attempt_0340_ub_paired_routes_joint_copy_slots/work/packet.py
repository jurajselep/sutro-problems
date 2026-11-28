"""Exhaust a fixed packet around the two useful B[3,1] copies."""
from collections import Counter
from pathlib import Path

from search import HERE, describe, ea, input_routes
from probe import rebuild


def topological(p, s, e):
    nodes=p.ops[s:e]
    local={op.dest for op in nodes}

    def visit(done,left,available):
        if not left:
            yield done
        else:
            for i in left:
                op=nodes[i]
                if all(v not in local or v in available for v in op.srcs):
                    yield from visit(done+[op],[j for j in left if j!=i],available|{op.dest})

    return visit([],list(range(len(nodes))),set())


def main():
    root=29
    p,_=ea.parse_ir_to_ssa((HERE/'first_tie.ir').read_text())
    _,copies,uses=input_routes(p)
    relay,final=copies[root]
    start,end=relay-1,final+5
    pool=[]
    phases=((1,1,2,2),(1,2,2,2),(0,1,2,2),(1,0,2,2))
    for ops in topological(p,start,end):
        baseline=ea.canonicalize_ssa(ea.SSAProgram(p.ops[:start]+ops+p.ops[end:],p.outputs))
        _,cs,us=input_routes(baseline)
        a,b=cs[root]
        rs=[i for i,_ in us[root]]
        for part in phases:
            if any(i<a and k or i<b and k==2 for i,k in zip(rs,part)):
                continue
            if not any(i<b and k==1 for i,k in zip(rs,part)):
                continue
            pool.append(rebuild(baseline,{root:((a,b),part)}))
    seen=set()
    counts=Counter()
    for q in pool:
        if q is None or tuple(q.ops) in seen:
            continue
        seen.add(tuple(q.ops))
        addr,score,exact=ea.solve_tier_exact(q,max_tier=8,cutoff=666,time_limit=1)
        counts[score,exact,bool(addr)]+=1
        if addr and exact and score<665:
            ir=ea.emit_ir_from_ssa(q,addr)
            assert ea.verify_and_score_ir(ir)==score
            print('witness',score,describe(q,addr,root),flush=True)
            (HERE/'packet.ir').write_text(ir)
            return
        if len(seen)%100==0:
            print('progress',len(seen),flush=True)
    print('summary',start,end,len(seen),sorted(counts.items()),flush=True)


if __name__=='__main__':
    main()
