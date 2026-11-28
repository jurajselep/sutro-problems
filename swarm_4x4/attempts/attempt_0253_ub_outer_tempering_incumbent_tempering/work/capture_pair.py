"""Move two exterior captures together and repartition their tile-input uses."""
import argparse
from collections import Counter, defaultdict
import itertools as it
import random
import time
from probe import tiles, measure
from search import SSAOp, SSAProgram, canonicalize_ssa, parse_ir_to_ssa, verify_and_score_ir
from pathlib import Path

def moves(program, tile_id, rng):
    rows,inner,cols,_ = tiles[tile_id]
    active = {4*i+k for i,k in it.product(rows,inner)}
    active.update(16+4*k+j for k,j in it.product(inner,cols))
    ops=program.ops
    roots={v:v for v in range(32)}
    capture=defaultdict(list)
    uses=defaultdict(list)
    pos={op.dest:i for i,op in enumerate(ops)}
    for op in ops:
        if op.code=='copy' and op.srcs[0] in roots:
            root=roots[op.srcs[0]]
            roots[op.dest]=root
            if root in active:
                capture[root].append(op.dest)
        else:
            for i,s in enumerate(op.srcs):
                if s in roots and roots[s] in active:
                    uses[roots[s]].append((op.dest,i,s))
    pairs=[((u,a),(v,b)) for u,v in it.combinations(sorted(capture),2)
           for a,b in it.product(capture[u],capture[v])]
    for _ in range(152):
        (u,a),(v,b)=rng.choice(pairs)
        fixed=[op for op in ops if op.dest not in (a,b)]
        gaps={op.dest:i for i,op in enumerate(fixed)}
        insert=defaultdict(list)
        decisions={}
        # Coupled shifts and reroutes preserve the core schedule.
        shift=rng.choice((-7,-4,-2,-1,0,1,2,4,7))
        for root, rep in ((u,a),(v,b)):
            op=ops[pos[rep]]
            if op.srcs[0] in (a,b):
                break
            old=pos[rep]-int(pos[b if rep==a else a]<pos[rep])
            latest=min([len(fixed)]+[gaps[x.dest] for x in fixed
                                   if x.code=='copy' and rep in x.srcs])
            earliest=gaps.get(op.srcs[0],-1)+1
            desired=old+(shift if rep==a or rng.random()<.65 else -shift)
            if rng.random()<.35:
                use,*_=rng.choice(uses[root])
                desired=gaps[use]+rng.choice((0,0,-1))
            t=max(earliest,min(latest,desired))
            insert[t].append(op)
            candidates=[root,*capture[root]]
            for dest,i,source in uses[root]:
                before=gaps[dest]
                available=[s for s in candidates if
                           (t<=before if s==rep else gaps.get(s,-1)<before)]
                if source not in available or rng.random()<.42:
                    decisions[dest,i]=rng.choice(available)
        else:
            result=[]
            for k in range(len(fixed)+1):
                result.extend(insert[k])
                if k<len(fixed):
                    op=fixed[k]
                    srcs=tuple(decisions.get((op.dest,i),s) for i,s in enumerate(op.srcs))
                    result.append(SSAOp(op.code,op.dest,srcs))
            if result!=ops:
                yield canonicalize_ssa(SSAProgram(result,program.outputs))

def run(args):
    ir=Path(args.source).read_text()
    program,_=parse_ir_to_ssa(ir)
    best=current=verify_and_score_ir(ir)
    incumbent=program
    Path(args.output).write_text(ir)
    rng=random.Random(args.seed)
    start=time.monotonic()
    seen=set()
    counts=Counter()
    print('start',best,flush=True)
    while time.monotonic()-start<args.seconds:
        for candidate in moves(program,args.tile,rng):
            if time.monotonic()-start>=args.seconds:
                break
            key=tuple(candidate.ops),candidate.outputs
            if key in seen:
                continue
            seen.add(key)
            counts['checked']+=1
            ir,cost,exact=measure(candidate,cutoff=current+1,limit=.15)
            if not ir:
                continue
            if cost<best:
                best,incumbent=cost,candidate
                Path(args.output).write_text(ir)
                print('best',best,exact,dict(counts),flush=True)
            if cost<current or rng.random()<.30:
                current,program=cost,candidate
                counts['accepted']+=1
                break
        else:
            program,current=incumbent,best
    print('done',best,dict(counts),flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('tile',type=int)
    parser.add_argument('source')
    parser.add_argument('output')
    parser.add_argument('--seed',type=int,default=253)
    parser.add_argument('--seconds',type=float,default=90)
    run(parser.parse_args())
