"""Replace a late B capture and permute its complete product/reduction blocks."""
import argparse
from collections import Counter
from itertools import permutations,product
from pathlib import Path
import random
import sys
import time

from relay_probe import ea,input_routes,rebuild,WORK
sys.path.append(str(next(WORK.parents[1].glob('attempt_0340*/work'))))
from ordered_tiers import allocate


def cases(p,root,successor):
    _,copies,uses = input_routes(p)
    own=[i for i,_ in uses[root]]
    later=[i for i,_ in uses[successor]]
    s,e=own[0],later[0]
    values={p.ops[i].dest:j for j,i in enumerate(own)}
    blocks=[[] for _ in own]
    foreign=[]
    for i in range(s,e):
        op=p.ops[i]
        seen={values[v] for v in (*op.srcs,op.dest) if v in values}
        if len(seen)>1:
            return
        if not seen:
            foreign.append(i)
            continue
        k=seen.pop()
        values[op.dest]=k
        blocks[k].append(i)
    for order in permutations(range(4)):
        for boundary in (0,2,4):
            run=[i for j in order[:boundary] for i in blocks[j]]
            run.extend(foreign)
            run.extend(i for j in order[boundary:] for i in blocks[j])
            ops=p.ops[:s]+[p.ops[i] for i in run]+p.ops[e:]
            live=set(range(32))
            for op in ops:
                if not set(op.srcs)<=live:
                    break
                live.add(op.dest)
            else:
                yield order,boundary,ea.canonicalize_ssa(ea.SSAProgram(ops,p.outputs))


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('label')
    ap.add_argument('paths',type=Path,nargs='+')
    ap.add_argument('--root',type=int,default=30)
    ap.add_argument('--successor',type=int,default=29)
    ap.add_argument('--cap',type=int,default=665)
    ap.add_argument('--limit',type=int,default=900)
    ap.add_argument('--descend',action='store_true')
    args=ap.parse_args()
    rng=random.Random(406)
    r=args.root
    best,rank=args.cap,()
    start=time.monotonic()
    for path in args.paths:
        p,_=ea.parse_ir_to_ssa(path.read_text())
        order_lists=[]
        for order,bound,q in cases(p,r,args.successor):
            _,copies,uses=input_routes(q)
            reads=[i for i,_ in uses[r]]
            queue=[]
            choices=[(1,1,2,2),(1,2,2,2),(1,2,1,2),(0,1,2,2),(1,0,2,2),(1,2,2,0)]
            for part in choices:
                early,late=reads[part.index(1)],reads[part.index(2)]
                slots1=sorted({early,max(0,early-1),*(a for a in copies[r] if a<=early)})
                slots2=sorted({late,max(early+1,late-1),early+1})
                for a,b in product(slots1,slots2):
                    queue.append((a,b,part))
            rng.shuffle(queue)
            order_lists.append((order,bound,q,queue))
        rng.shuffle(order_lists)
        seen=set()
        stats=Counter()
        for k in range(max(len(row[3]) for row in order_lists)):
            for order,bound,q,queue in order_lists:
                if k>=len(queue) or len(seen)>=args.limit:
                    continue
                a,b,part=queue[k]
                t=rebuild(q,{r:((a,b),part)})
                if t is None or tuple(t.ops) in seen:
                    continue
                seen.add(tuple(t.ops))
                if args.descend:
                    addr,score,exact=allocate(t,r,best,.8)
                else:
                    addr,score,exact=ea.solve_tier_exact(t,max_tier=8,time_limit=.8,cutoff=best+1)
                if addr is None:
                    stats['cutoff' if score<10**9 else 'unresolved']+=1
                    continue
                _,copies,uses=input_routes(t)
                x,y=copies[r]
                homes=[addr[r],addr[t.ops[x].dest],addr[t.ops[y].dest]]
                tiers=tuple(map(ea.addr_cost,homes))
                quality=(len(set(part)),len(set(tiers)),b-a)
                stats[score,exact]+=1
                if exact and (score<best or (score==best and quality>rank)):
                    ir=ea.emit_ir_from_ssa(t,addr)
                    assert ea.verify_and_score_ir(ir)==score
                    (WORK/f'{args.label}.ir').write_text(ir)
                    (WORK/f'{args.label}.recipe').write_text(repr((str(path),r,args.successor,order,bound,a,b,part,score))+'\n')
                    print('witness',score,path,order,bound,r,(a,b,part),homes,tiers,(x,y),flush=True)
                    best,rank=score,quality
            if len(seen)>=args.limit:
                break
        print('summary',path,len(order_lists),len(seen),dict(stats),round(time.monotonic()-start,2),flush=True)

if __name__=='__main__':
    main()
