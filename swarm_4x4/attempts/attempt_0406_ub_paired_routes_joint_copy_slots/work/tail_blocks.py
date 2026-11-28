"""Repartition B[3,0] through a relay between entire product/reduction blocks."""
from collections import Counter
from itertools import permutations, product
from pathlib import Path
import argparse
import random
import time
import sys

from relay_probe import ea, input_routes, rebuild, WORK
sys.path.append(str(next(WORK.parents[1].glob('attempt_0340*/work'))))
from ordered_tiers import allocate


def orders(seed, root):
    roots, copies, uses = input_routes(seed)
    start = min(copies[root])
    # Color each remaining instruction by the terminal multiplication it descends from.
    block_id = {seed.ops[i].dest:j for j,(i,_) in enumerate(uses[root])}
    blocks = [[] for _ in uses[root]]
    for i in range(start,len(seed.ops)):
        if i in copies[root]:
            continue
        op = seed.ops[i]
        colors = {block_id[v] for v in (*op.srcs,op.dest) if v in block_id}
        if len(colors)!=1:
            return
        color, = colors
        block_id[op.dest] = color
        blocks[color].append(i)
    for order in permutations(range(len(blocks))):
        suffix = [i for b in order for i in blocks[b]]
        yield start, tuple(suffix), ea.canonicalize_ssa(ea.SSAProgram(
              seed.ops[:start]+[seed.ops[i] for i in copies[root]]+[seed.ops[i] for i in suffix],seed.outputs))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('label')
    ap.add_argument('paths',nargs='+',type=Path)
    ap.add_argument('--descend',action='store_true')
    ap.add_argument('--cap',type=int,default=666)
    ap.add_argument('--early',type=int,default=0)
    args = ap.parse_args()
    rng = random.Random(406)
    best,rank = args.cap,()
    begin=time.monotonic()
    for path in args.paths:
        seed,_ = ea.parse_ir_to_ssa(path.read_text())
        stats=Counter()
        seen=set()
        root=28
        for start,suffix,p in orders(seed,root):
            _, cs,us = input_routes(p)
            reads=[i for i,_ in us[root]]
            menu=[]
            for part in product(range(3),repeat=4):
                if part.count(2)<2 or part[-1]!=2 or 1 not in part:
                    continue
                early=reads[part.index(1)]
                late=reads[part.index(2)]
                handoff=min(i for i,k in zip(reads,part) if k>0)
                for a,b in product(range(max(0,start-args.early),handoff+1),range(early+1,late+1)):
                    menu.append((a,b,part))
            rng.shuffle(menu)
            for a,b,part in menu:
                q=rebuild(p,{root:((a,b),part)})
                if q is None or tuple(q.ops) in seen:
                    continue
                seen.add(tuple(q.ops))
                if args.descend:
                    addr,score,exact=allocate(q,root,best,.7)
                else:
                    addr,score,exact=ea.solve_tier_exact(q,max_tier=8,cutoff=best+1,time_limit=.7)
                if addr is None:
                    stats['cutoff' if score<10**9 else 'unresolved']+=1
                    continue
                stats[score,exact]+=1
                _,cs,us=input_routes(q)
                x,y=cs[root]
                homes=[addr[root],addr[q.ops[x].dest],addr[q.ops[y].dest]]
                tiers=tuple(map(ea.addr_cost,homes))
                quality=(len(set(part)),len(set(tiers)),tiers[0]>tiers[1]>tiers[2])
                if exact and (score<best or score==best and quality>rank):
                    ir=ea.emit_ir_from_ssa(q,addr)
                    assert ea.verify_and_score_ir(ir)==score
                    (WORK/f'{args.label}.ir').write_text(ir)
                    (WORK/f'{args.label}.recipe').write_text(repr((str(path),start,suffix,a,b,part,score))+'\n')
                    print('witness',score,path,(start,suffix),(a,b,part),homes,tiers,(x,y),flush=True)
                    best,rank=score,quality
            print('order',path,suffix,len(seen),dict(stats),round(time.monotonic()-begin,2),flush=True)
        print('summary',path,len(seen),dict(stats),flush=True)

if __name__=='__main__':
    main()
