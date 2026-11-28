"""Group the last two reads so a descending relay can hand off address one."""
import argparse
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import random
import time

from joint import HERE, analyze, compiled, ea, input_routes
from packet_gap import allocate
from pilot import routed

def main():
    pa=argparse.ArgumentParser()
    pa.add_argument('source',type=Path)
    pa.add_argument('label')
    pa.add_argument('--cap',type=int,default=668)
    pa.add_argument('--seconds',type=float,default=110)
    pa.add_argument('--late',action='store_true')
    args=pa.parse_args()
    start=time.monotonic()
    base,_=ea.parse_ir_to_ssa(args.source.read_text())
    _, _, uses=input_routes(base)
    orders=[]
    for root in (28,29,30,31,7,11,15):
        rows=[i for i,_ in uses[root]]
        for i,j in combinations(rows,2):
            # Collapse the space between the two products in either direction.
            for moved,gap in ((j,i),(j,i+1),(i,j),(i,j+1)):
                changed=routed(base,((gap,(moved,)),),{})
                if changed and tuple(changed.ops)!=tuple(base.ops):
                    orders.append((root,moved,gap,changed))
    random.Random(529).shuffle(orders)
    best=args.cap
    seen=set()
    count=Counter()
    for root,moved,gap,base in orders:
        _,cc,uses=input_routes(base)
        group=[i for i,_ in uses[root]]
        pairs=[(a,b) for a,b in combinations(range(4),2) if group[b]-group[a]<=2]
        for a,b in pairs:
            if args.late and (a,b)!=(2,3):
                continue
            for other in product(range(2),repeat=2):
                if 1 not in other or args.late and other!=(0,1):
                    continue
                remaining=iter(other)
                part=tuple(2 if k in (a,b) else next(remaining) for k in range(4))
                first=min(i for i,k in zip(group,part) if k!=0)
                last=group[a]
                ga=set(range(max(0,first-2),first+1))|{i for i in cc[root] if i<=first}
                gb=set(range(max(0,last-2),last+1))
                for x,y in product(sorted(ga),sorted(gb)):
                    if x>=y or args.late and x<=group[0] or time.monotonic()-start>args.seconds:
                        continue
                    for trace in compiled(base,{root:((x,y),part)}):
                        key=tuple(trace.ops)
                        if key in seen:
                            continue
                        seen.add(key)
                        _,copies,uses=input_routes(trace)
                        nodes=(root,*[trace.ops[i].dest for i in copies[root]])
                        addresses,score,exact=allocate(trace,(),best,nodes)
                        count[str(score) if addresses and exact else 'excluded' if exact else 'unresolved']+=1
                        if not addresses or not exact:
                            continue
                        ir=ea.emit_ir_from_ssa(trace,addresses)
                        assert ea.verify_and_score_ir(ir)==score
                        info=analyze(trace,addresses,(root,))
                        if score<best or not (HERE/f'{args.label}.ir').exists():
                            best=score
                            (HERE/f'{args.label}.ir').write_text(ir)
                            recipe=(str(args.source),root,moved,gap,(x,y),part,score,info)
                            (HERE/f'{args.label}.recipe').write_text(repr(recipe)+'\n')
                            print('witness',recipe,flush=True)
        if time.monotonic()-start>args.seconds or best<665:
            break
    print('summary',len(seen),dict(count),round(time.monotonic()-start,1),flush=True)

if __name__=='__main__':
    main()
