"""Screen later-use relay routes across alternate incumbent-cost traces."""
import argparse
from collections import Counter
import hashlib
from pathlib import Path
import random
import sys

import numpy as np

from search import HERE, describe, ea
from probe import rebuild
from paired_price import Screen, SCALE, collect, priced_routes


def convert(row):
    return tuple(map(int,row[1:1+row[0]])),tuple(map(int,row[-4:]))


def primary_menu(screen, root, cap, radius, margin, all_served):
    target = []
    reads = [p for p,_ in screen.uses[root]]
    for part, gaps, costs in priced_routes(screen,root,2,'relay-served',radius):
        if part.count(2)<2 or all_served and 0 not in part:
            continue
        first_final = min(p for p,k in zip(reads,part) if k==2)
        first_relay = min(p for p,k in zip(reads,part) if k==1)
        # The relay serves a product before the second copy is born.
        bound = (costs + screen.offsets).max(axis=1)
        valid = ((gaps[:,0]<=first_relay) & (gaps[:,1]>first_relay) &
                 (gaps[:,1]<=first_final) & (bound<=cap*SCALE+margin))
        for i in np.flatnonzero(valid):
            target.append((int(bound[i]),(tuple(map(int,gaps[i])),part),costs[i]))
    return target


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('label')
    ap.add_argument('paths',type=Path,nargs='+')
    ap.add_argument('--cap',type=int,default=665)
    ap.add_argument('--limit',type=int,default=200)
    ap.add_argument('--radius',type=int,default=40)
    ap.add_argument('--pair',action='store_true')
    ap.add_argument('--all-served',action='store_true')
    ap.add_argument('--descending',action='store_true')
    args = ap.parse_args()
    rng = random.Random(340)
    best = args.cap
    rank = ()
    all_seen = set()
    for path in args.paths:
        program,_ = ea.parse_ir_to_ssa(path.read_text())
        if tuple(program.ops) in all_seen:
            continue
        all_seen.add(tuple(program.ops))
        screen = Screen(program,8)
        todo = []
        neighbors = {}
        for root in range(32):
            rows = primary_menu(screen,root,best,args.radius,2*SCALE if args.pair else 0,args.all_served)
            if args.pair and rows:
                peer = sorted((r for r in range(32) if r!=root),
                     key=lambda r: (not bool(set(i for i,_ in screen.uses[root]) & set(i for i,_ in screen.uses[r])),
                                    min(abs(x-y) for x,_ in screen.uses[root] for y,_ in screen.uses[r])))[:6]
                vector = np.array([r[2] for r in rows])
                for r in peer:
                    if r not in neighbors:
                        neighbors[r]=collect(priced_routes(screen,r,1,'transport',args.radius))
                    opts,deltas=neighbors[r]
                    offset=np.array(screen.offsets)
                    ok=(deltas+vector.min(axis=0)+offset<=best*SCALE).all(axis=1)
                    for i in np.flatnonzero(ok):
                        joint=(vector+deltas[i]+offset).max(axis=1)
                        for j in np.flatnonzero(joint<=best*SCALE):
                            a=rows[j][1]
                            todo.append((int(joint[j]),root,{root:a,r:convert(opts[i])}))
            else:
                todo.extend((b,root,{root:key}) for b,key,_ in rows)
        rng.shuffle(todo)
        todo.sort(key=lambda row:(row[0],-len(set(row[2][row[1]][1]))))
        trial_seen=set()
        stats=Counter()
        print('screen',path,len(todo),'floor',min((r[0]/SCALE for r in todo),default=None),flush=True)
        for lb, root, edits in todo:
            if lb>best*SCALE or len(trial_seen)>=args.limit:
                break
            for ordered in (edits,dict(reversed(edits.items()))) if len(edits)>1 and len({g for gs,_ in edits.values() for g in gs})<3 else (edits,):
                p=rebuild(program,ordered)
                if p is None or tuple(p.ops) in trial_seen:
                    continue
                trial_seen.add(tuple(p.ops))
                if args.descending:
                    from ordered_tiers import allocate
                    addr,cost,exact=allocate(p,root,best,.8)
                else:
                    addr,cost,exact=ea.solve_tier_exact(p,max_tier=8,cutoff=best+1,time_limit=.8)
                assert cost*SCALE>=lb
                stats['exact witness' if addr and exact else 'timeout' if (cost>=10**9 and not exact) or addr else 'excluded']+=1
                if addr and exact:
                    info=describe(p,addr,root)
                    ranking=(len(set(info[1])),len(set(info[2])),info[3][1]-info[3][0])
                    if cost<best or not rank or cost==best and ranking>rank:
                        ir=ea.emit_ir_from_ssa(p,addr)
                        assert ea.verify_and_score_ir(ir)==cost
                        (HERE/f'{args.label}.ir').write_text(ir)
                        print('witness',cost,path,edits,info,lb/SCALE,hashlib.sha256(ir.encode()).hexdigest(),flush=True)
                        rank,best=ranking,cost
                    if best<=664:
                        return
        print('summary',len(trial_seen),dict(stats),flush=True)


if __name__=='__main__':
    main()
