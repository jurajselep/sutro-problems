"""Search joint routes and global physical placements through two staging cuts."""
from collections import Counter, defaultdict
from bisect import bisect_right
import hashlib
from itertools import product
import json
import math
from pathlib import Path
import random
import sys
import time

work = Path(__file__).resolve().parent
sys.path.insert(0, str(next(work.parents[1].glob("attempt_0106_*")) / "work"))
from relay import ea, input_routes

seed = (work / "panel_relay_665.ir").read_text()
assert ea.verify_and_score_ir(seed) == 665
base, base_addresses = ea.parse_ir_to_ssa(seed)
_, copies, reads = input_routes(base)
roots = (7, 29)
assert [copies[r] for r in roots] == [[85,86],[112,113]]
assert [len(reads[r]) for r in roots] == [4,4]
rng = random.Random(110665)
stop = time.monotonic()+167
skip = set(copies[7]+copies[29])
fixed = [(i,op) for i,op in enumerate(base.ops) if i not in skip]
skipped_prefix = [sum(j<i for j in skip) for i in range(len(base.ops)+1)]
def anchor(i): return i-skipped_prefix[i]

# Original slot extents in the copy-free reference. The source partition can
# use the original, the relay, or its child for any of the four product reads.
activations = {r: [anchor(i) for i,_ in reads[r]] for r in roots}
base_specs = {r:(anchor(copies[r][0]),anchor(copies[r][1]),(1,2,2,2)) for r in roots}
def random_spec(r):
    uses=activations[r]
    if rng.random()<.55:
        part=(1,2,2,2)
    else:
        part=tuple(rng.choices(range(3),[1,3,6],k=4))
        if 2 not in part: part=(1,2,2,2)
    last1=min(u for u,k in zip(uses,part) if k)
    last2=min(u for u,k in zip(uses,part) if k==2)
    g1=max(0, last1-rng.choices(range(13),[10,8,6,5,4,3,2,2,1,1,1,1,1])[0])
    g2=max(g1,last2-rng.choices(range(13),[5,5,4,4,3,3,2,2,1,1,1,1,1])[0])
    if rng.random()<.4: g2=g1
    return g1,g2,part

def build(sa,sb,switch):
    rewrite={}
    at=defaultdict(list)
    start=32+len(base.ops)
    for r,spec in zip(roots,(sa,sb)):
        first,second,part=spec
        av=(r,start,start+1);start+=2
        at[first].append(ea.SSAOp('copy',av[1],(av[0],)))
        at[second].append(ea.SSAOp('copy',av[2],(av[1],)))
        rewrite.update({key:av[k] for key,k in zip(reads[r],part)})
    # Shared product consumes both staged A and B. Exchange its downstream
    # reductions across other ready operations without changing either DAG.
    steps=fixed[:]
    if switch:
        left,right=switch
        node=steps.pop(left); steps.insert(right,node)
    ops=[]
    for j,(original,op) in enumerate(steps):
        ops.extend(at[j])
        ops.append(ea.SSAOp(op.code,op.dest,tuple(rewrite.get((original,k),v) for k,v in enumerate(op.srcs))))
    available=set(range(32))
    for op in ops:
        if any(src not in available for src in op.srcs): return None
        available.add(op.dest)
    return ea.canonicalize_ssa(ea.SSAProgram(ops,base.outputs))

def occupancy(pr, assignment):
    _,birth,end,_,_,_=ea.extract_liveness_and_cliques(pr)
    _,cc,_=input_routes(pr)
    sem=ea.decompile_semantics(pr)
    results=[]
    for r in roots:
        if len(cc[r])!=2: return ()
        t=cc[r][1]+1
        owner=next((v for v in range(len(end)) if birth[v]<=t<end[v] and assignment[v]==1),None)
        results.append((r,tuple(math.isqrt(assignment[v]-1)+1 for v in [r,*[pr.ops[i].dest for i in cc[r]]]),repr(sem.get(owner))))
    return tuple(results)

# Start with all +/- two gaps near the reference. A shared expensive input
# may be held in tier 1 for one, two, three, or all uses.
def local_grid(r):
    opts=[]
    ref=base_specs[r][0]
    for g1 in range(ref-3, ref+1):
        for g2 in range(g1,activations[r][1]+1):
            for part in ((1,2,2,2),(1,1,2,2),(1,1,1,2),(0,1,2,2)):
                if all(k==0 or (g1 if k==1 else g2)<=u for u,k in zip(activations[r],part)):
                    opts.append((g1,g2,part))
    return opts

grid_a,grid_b=map(local_grid,roots)
counts=Counter();occ=Counter();seen=set()
best_cost=665;archive=[(*base_specs.values(),None)]; known_states=set(archive)
(work/'best.ir').write_text(seed)
def examine(sa,sb,move,origin):
    global best_cost
    if time.monotonic()>=stop:return
    spec=(sa,sb,move)
    if spec in seen: return
    seen.add(spec)
    pr=build(*spec)
    if pr is None: counts['invalid_order']+=1;return
    counts['priced']+=1
    allocation,score,optimal=ea.solve_tier_exact(pr,cutoff=666,max_tier=8,time_limit=.24)
    if allocation is None:
        counts['strict_cutoff']+=score>=666;counts['unresolved']+=score<666;return
    ir=ea.emit_ir_from_ssa(pr,allocation)
    assert score==ea.verify_and_score_ir(ir)
    counts[f'verified_{score}']+=1
    key=occupancy(pr,allocation);occ[str(key)]+=1
    if score==665 and len(archive)<700:
        archive.append(spec)
    if score<best_cost:
        (work/'best.ir').write_text(ir);best_cost=score
        (work/'best_move.json').write_text(json.dumps({"a":sa,"b":sb,"move":move,"origin":origin}))
        print("improvement",score,spec,flush=True)

examine(*base_specs.values(),None,"control")
grid=list(product(grid_a,grid_b)); rng.shuffle(grid)
for seq in range(100000):
    if time.monotonic()>=stop or best_cost<=664:break
    if seq%4==0 and seq//4<len(grid):
        sa,sb=grid[seq//4]; move=None;origin='cartesian'
    else:
        sa,sb,move=rng.choice(archive)
        if seq%4==1:
            sa,sb=random_spec(7),random_spec(29); origin='joint'
        elif seq%4==2:
            if rng.randrange(2): sa=random_spec(7)
            else: sb=random_spec(29)
            origin='reroute'
        else:
            ctr=rng.choice([activations[7][0],activations[7][1],activations[7][2],activations[29][0],activations[29][1]])
            left=ctr+rng.randint(-4,4)
            move=(left,left+rng.choice([-5,-4,-3,-2,-1,1,2,3,4,5]))
            origin='order'
    examine(sa,sb,move,origin)
    if seq and seq%1000==0:print("progress",seq,dict(counts),"boundary signatures",len(occ),flush=True)
print("final",best_cost,dict(counts),"paired boundary signatures",len(occ),flush=True)
(work/'occupancies.json').write_text(json.dumps(dict(occ),indent=2))
(work/'summary.json').write_text(json.dumps(dict(best=best_cost,counts=dict(counts),boundary_signatures=len(occ),tested=len(seen))))
