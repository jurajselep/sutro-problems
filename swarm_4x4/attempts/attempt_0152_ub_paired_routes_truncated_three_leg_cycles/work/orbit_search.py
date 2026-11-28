"""Probe genuine order-three tensor-leg orbits in a classical product cube."""
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
import json, os, sys, time
from pathlib import Path

w=Path(__file__).resolve().parent
sys.path.insert(0,str(next(w.parents[1].glob("attempt_0139_*/work"))))
from panels import dependencies, ea, rewrite

# Distinct orientations for the three two-point axis maps, modulo simultaneous
# bit-complement. Each transformed term stays among the same 2x2x2 monomials.
def cube_orbits(values):
    cubes=set()
    for pair_i,pair_k,pair_j in product(combinations(range(4),2),repeat=3):
        for k_flip,j_flip in product((0,1),repeat=2):
            axes=[pair_i,pair_k[::(-1 if k_flip else 1)],pair_j[::(-1 if j_flip else 1)]]
            def term(b):return values[tuple(axes[d][x] for d,x in enumerate(b))]
            cycles=[]
            for bits in ((1,0,0),(0,1,1)):
                cycles.append(tuple(term(bits[i:]+bits[:i]) for i in range(3)))
            for dirs in ((1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)):
                pairs=tuple(sorted((v,cycle[(i+step)%3]) for step,cycle in zip(dirs,cycles) if step for i,v in enumerate(cycle)))
                if pairs in cubes: continue
                cubes.add(pairs)
                yield pairs

def regenerate(trace, roots):
    """Replace a touched input's capture tree by a new contiguous read segment."""
    aliases,_=dependencies(trace)
    for root in roots:
        remainder=[op for op in trace.ops if not(op.code=="copy" and aliases[op.dest]==root)]
        idx=[i for i,op in enumerate(remainder) if op.code=="mul" and any(aliases[src]==root for src in op.srcs)]
        if len(idx)!=4: continue
        fresh=max(op.dest for op in trace.ops)+1
        gap=lambda n:max(-1,n-1)
        for start,end in [(0,2),(1,3),(2,4),(0,3),(1,4),(0,4)]:
            # Two possible placements: immediately before the run, or just
            # after the previous use (including free initial placement).
            for place in {idx[start], idx[start-1]+1 if start else 0}:
                ops=[]
                for i,op in enumerate(remainder):
                    if i==place:ops.append(ea.SSAOp('copy',fresh,(root,)))
                    if i in idx:
                        new_src=tuple((fresh if i in idx[start:end] else root) if aliases[src]==root else src for src in op.srcs)
                        op=ea.SSAOp('mul',op.dest,new_src)
                    ops.append(op)
                yield (root,start,end,place),ea.canonicalize_ssa(ea.SSAProgram(ops,trace.outputs))

def main(seconds):
    t=time.monotonic(); start_cpu=time.process_time()
    base,_=ea.parse_ir_to_ssa((w/'control.ir').read_text())
    aliases,terms=dependencies(base)
    seed_score=ea.verify_and_score_ir((w/'control.ir').read_text())
    data=sorted(cube_orbits(terms),key=lambda pairs:(sum(abs(a-b) for a,b in pairs),len(pairs),pairs))
    seq={v:i for i,v in enumerate(terms.values())}
    # Retain the actual order of the two cheap B captures (discovered in 139).
    def ranking(pairs):
        slot_to_target=dict(pairs); bs={19:[],23:[]}
        for s in terms.values():
            target=slot_to_target.get(s,s)
            b=aliases[base.ops[target-32].srcs[1]]
            if b<16:b=aliases[base.ops[target-32].srcs[0]]
            if b in bs:bs[b].append(seq[s])
        violation=sum(i>j for i in bs[19] for j in bs[23])
        return (violation, sum(abs(a-b) for a,b in pairs),len(pairs),pairs)
    data.sort(key=ranking)
    seen=set(); stats=Counter(); thresholds={}; best=10000; leader=None; leaders=[]; hist=Counter()
    def check(trace, info, phase):
        nonlocal best,leader,leaders
        fingerprint=sha256(repr((tuple(trace.ops),trace.outputs)).encode()).digest()
        if fingerprint in seen:return
        seen.add(fingerprint);stats[phase]+=1
        # Preserve a small shortlist for a qualitatively different allocation
        # phase. A floating dual screen never certifies global impossibility.
        threshold=leaders[-1][0] if len(leaders)==7 and phase=='cycle' else (best+1 if phase=='stage' else None)
        assignment,cost,exact=ea.solve_tier_exact(trace,max_tier=8,cutoff=threshold,time_limit=1)
        if not assignment:
            stats['screened_or_unsolved']+=1;return
        ir=ea.emit_ir_from_ssa(trace,assignment)
        actual=ea.verify_and_score_ir(ir);assert actual==cost
        hist[actual]+=1;stats['verified']+=1;stats['exact_fixed_layout']+=bool(exact)
        if phase=='cycle':
            leaders=sorted(leaders+[(cost,fingerprint,info,trace)],key=lambda r:(r[0],r[1]))[:7]
        if actual<best:
            best=actual;leader=info;(w/'best_orbit.ir').write_text(ir)
            print('record',phase,actual,fingerprint.hex()[:12],flush=True)
    # Interleave local three-term and six-term supports, not just the best
    # ranked one-cycle cases. Eager chains change reduction DAG topology.
    pools={n:[r for r in data if len(r)==n] for n in (3,6)}
    for j in range(max(map(len,pools.values()))):
        for n in (3,6):
            if j>=len(pools[n]):continue
            pairs=pools[n][j];mapping=dict(pairs)
            for routing,reduction in [('pull','old'),('recent','chain'),('incumbent','split')]:
                if time.monotonic()-t >= seconds*.62:break
                trace=rewrite(base,aliases,mapping,routing,reduction)
                check(trace,dict(pairs=pairs,routing=routing,reduction=reduction),'cycle')
        if time.monotonic()-t >= seconds*.62:break
    ranked=list(leaders)
    for _,_,info,trace in ranked:
        touched={aliases[src] for ab in info['pairs'] for dest in ab for src in base.ops[dest-32].srcs}
        for stage,trial in regenerate(trace, sorted(touched)):
            if time.monotonic()-t>=seconds:break
            check(trial,dict(**info,new_capture=stage),'stage')
        if time.monotonic()-t>=seconds:break
    assert (w/'best_orbit.ir').exists()
    assert ea.verify_and_score_ir((w/'best_orbit.ir').read_text())==best
    result=dict(seconds=round(time.monotonic()-t,3),cpu_seconds=round(time.process_time()-start_cpu,3),
        control=seed_score,best=best,move=leader,attempted_unique=len(seen),stats=stats,physical_scores=hist,
        generated_unique_orbits=len(data),best_pre_restage=[v[0] for v in ranked])
    (w/'outcome.json').write_text(json.dumps(result,indent=2)+'\n')
    print('finish',result['seconds'],result['stats'],best,flush=True)

if __name__=='__main__':main(float(sys.argv[1]) if len(sys.argv)>1 else 120)
