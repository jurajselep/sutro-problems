"""Enumerate paired late interleavings with explicit two-tier A row routing."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import argparse
import random
import warnings

import numpy as np

from dual import ea, solve
from local_lib import order_ops

W = Path(__file__).resolve().parent
CAP = 666

def gen(pg, sector, limit):
    sem = ea.decompile_semantics(pg)
    n = len(pg.ops)
    base = list(pg.ops)
    _, prices, _ = solve(pg, range(n))
    per_event = np.diff(prices, axis=0)
    caps = np.arange(1, 14, 2)
    tiers = np.arange(1, 9) * 256
    rng = random.Random(79 + sector)
    stage = [[o.dest for o in base if o.code == 'mul' and sem[o.dest][1]%4==c
              and sem[o.dest][2]==8] for c in range(4)]
    stage.sort()
    all_uses = {r: sorted(v for col in stage for v in col if sem[v][1]//4==r)
                for r in range(4)}
    old_cp = {r: [o.dest for o in base if o.code=='copy' and sem[o.dest]==('A',r,3)]
              for r in range(4)}
    stagers = {o.dest: [u.dest for u in base if o.dest in u.srcs and u.code == 'mul']
               for o in base if o.code == 'copy' and sem[o.dest][:2] == ('B',3)}
    row_by_dest = {o.dest: o for o in base}
    best = []
    seen = set()
    patterns = [(0,0), (15,0), (3,0), (7,0), (14,0), (12,0), (8,0), (9,0),
                (15,14), (15,12), (15,8), (15,10), (15,13), (15,7)]
    modes = Counter()
    for left,right in zip(stage,stage[1:]):
        lo, hi = right[0], left[-1]
        candidates = [(x,y) for x,y in product(left,right)
                      if sem[x][1]//4 != sem[y][1]//4 and y-x <= 16]
        for x,y in candidates:
            r,s = (sem[v][1]//4 for v in (x,y))
            for kind in range(5):
                order = {v: v*32 for v in range(32+n+2)}
                if kind==0:
                    order[x],order[y]=order[lo]+11,order[hi]-11
                elif kind==1:
                    order[x],order[y]=order[y]+3,order[x]-3
                elif kind==2:
                    order[x],order[y]=order[hi]-4,order[lo]-4
                elif kind==3:
                    order[x],order[y]=order[hi]+3,order[hi]+4
                else:
                    order[x],order[y]=order[x]+34,order[y]-34
                for v in x,y:
                    for o in base:
                        if o.code=='add' and sem[o.dest][1]==sem[v][1] and o.dest>v:
                            order[o.dest]=max(order[u] for u in o.srcs)+1
                for v, use in stagers.items():
                    if x in use or y in use:
                        order[v] = min(order[v], min(order[u] for u in use)-2)
                keep = []
                for pat1,pat2 in product(patterns,repeat=2):
                    if not any(pat1+pat2) or (sector==0 and not any(p[1] for p in (pat1,pat2))):
                        continue
                    if sector==1 and all(p[1] for p in (pat1,pat2)):
                        continue
                    ops = base.copy()
                    pr = order.copy()
                    for row,(mask,fork_mask) in [(r,pat1),(s,pat2)]:
                        original = row*4+3
                        uses = sorted(all_uses[row], key=order.get)
                        root_val = original
                        if mask:
                            root_val = old_cp[row][0] if old_cp[row] else 32+len(ops)
                            first = (mask & -mask).bit_length()-1
                            pr[root_val] = pr[uses[first]]-2
                            cp = ea.SSAOp('copy',root_val,(original,))
                            if root_val-32<len(ops): ops[root_val-32]=cp
                            else: ops.append(cp)
                        fork_val = root_val
                        if fork_mask:
                            fork_val=old_cp[row][1] if len(old_cp[row])>1 else 32+len(ops)
                            first = (fork_mask & -fork_mask).bit_length()-1
                            pr[fork_val] = pr[uses[first]]-1
                            cp = ea.SSAOp('copy',fork_val,(root_val if sector==0 else original,))
                            if fork_val-32<len(ops): ops[fork_val-32]=cp
                            else: ops.append(cp)
                        for j,v in enumerate(uses):
                            o=ops[v-32]
                            target=fork_val if fork_mask>>j&1 else root_val if mask>>j&1 else original
                            ops[v-32]=ea.SSAOp('mul', v,
                                tuple(target if sem[u][0]=='A' else u for u in row_by_dest[v].srcs))
                    ordered=order_ops(ops,pr,pg.outputs)
                    ids=[o.dest for o in ordered]
                    if ids.index(x)==x-32 and ids.index(y)==y-32:
                        continue
                    q=ea.canonicalize_ssa(ea.SSAProgram(ordered,pg.outputs))
                    key=tuple(tuple(sorted(o.srcs)) for o in q.ops),q.outputs
                    if key in seen: continue
                    seen.add(key)
                    _,b,e,w,_,_=ea.extract_liveness_and_cliques(q)
                    rows=np.vstack([per_event[0],np.array([per_event[v-31] if v<32+n
                                                          else np.zeros(8,dtype=np.int64) for v in ids])])
                    pref=np.vstack([np.zeros(8,dtype=np.int64),np.cumsum(rows,axis=0)])
                    rank=int((np.min(np.asarray(w)[:,None]*tiers+pref[e]-pref[b],axis=1).sum()
                              -caps@pref[-1,:7]))
                    if rank>665*256: continue
                    # Favor variants for which unchanged-event pricing is tight.
                    keep.append((-rank, rng.random(), q, (x,y,kind,pat1,pat2)))
                keep.sort()
                best.extend(keep[:limit])
                modes[kind]+=len(keep)
    print('SCREENED',len(seen), 'priced', dict(modes), 'shortlisted',len(best),flush=True)
    return best

def run(seed, sector, limit):
    warnings.filterwarnings('ignore',message='Unrecognized options')
    pg,_=ea.parse_ir_to_ssa(Path(seed).read_text())
    options=gen(pg,sector,limit)
    best=1000
    counts=Counter()
    for index,(_,_,q,record) in enumerate(sorted(options),1):
        assignment,cost,exact=ea.solve_tier_exact(q,cutoff=CAP,max_tier=8,time_limit=.4)
        counts[cost]+=1
        if assignment and cost<best:
            ir=ea.emit_ir_from_ssa(q,assignment)
            assert ea.verify_and_score_ir(ir)==cost
            (W/f'masks{sector}.ir').write_text(ir)
            best=cost
            print('BEST',best,index,record,exact,flush=True)
            if cost<665: break
        if index%250==0:print('PROGRESS',index,'min',min(counts),'ties',counts[665],flush=True)
    print('FINAL',sum(counts.values()),dict(counts),'witness',best,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('seed')
    p.add_argument('sector',type=int)
    p.add_argument('limit',type=int)
    a=p.parse_args()
    run(a.seed,a.sector,a.limit)
