"""Resynthesize signed output trees around fixed shared nodes and exterior reads."""
from collections import Counter, defaultdict
import argparse
import random
import time
from pathlib import Path
from probe import tiles, measure
from search import SSAOp, SSAProgram, canonicalize_ssa, parse_ir_to_ssa, verify_and_score_ir

def rewrites(program, tile_id, rng, count):
    rows,_,columns,_=tiles[tile_id]
    ops=program.ops
    uses=Counter(s for op in ops for s in op.srcs)
    uses.update(program.outputs)
    pos={op.dest:i for i,op in enumerate(ops)}
    definition={op.dest:op for op in ops}
    cones=[]
    for row in rows:
        for col in columns:
            root=program.outputs[4*row+col]
            cone=set()
            terms=[]
            def expand(v, sign):
                op=definition.get(v)
                if not op or op.code not in ('add','sub') or (v!=root and uses[v]!=1):
                    terms.append((v,sign))
                    return
                cone.add(v)
                l,r=op.srcs
                expand(l,sign)
                expand(r,sign if op.code=='add' else -sign)
            expand(root,1)
            assert len(cone)+1==len(terms)
            cones.append((root,cone,terms))
    for _ in range(count):
        root,cone,leaves=rng.choice(cones)
        if len(cone)<2:
            continue
        fresh=sorted(cone-{root})
        core=[op for op in ops if op.dest not in cone]
        original={v:sum(op.dest not in cone for op in ops[:pos[v]]) for v in cone}
        index={op.dest:i for i,op in enumerate(core)}
        buckets=defaultdict(list)
        gaps={}
        terms=list(leaves)
        while len(terms)>1:
            a,b=rng.sample(range(len(terms)),2)
            left,sl=terms[a]
            right,sr=terms[b]
            if sl<sr and (len(terms)==2 or rng.random()<.64):
                left,right,sl,sr=right,left,sr,sl
            if len(terms)==2 and sl<0:
                break
            dest=fresh.pop(0) if fresh else root
            low=max(gaps.get(left,index.get(left,-1)+1),gaps.get(right,index.get(right,-1)+1))
            near=max(low,original[dest])
            if rng.random()<.40:
                gap=low
            else:
                gap=rng.randint(max(low,near-4),min(len(core),near+4))
            gaps[dest]=gap
            buckets[gap].append(SSAOp('add' if sl==sr else 'sub',dest,(left,right)))
            terms=[term for k,term in enumerate(terms) if k not in (a,b)]
            terms.append((dest,sl))
        else:
            result=[]
            for k in range(len(core)+1):
                result.extend(buckets[k])
                if k<len(core):
                    result.append(core[k])
            if result!=ops:
                yield canonicalize_ssa(SSAProgram(result,program.outputs))

def run(args):
    ir=Path(args.source).read_text()
    program,_=parse_ir_to_ssa(ir)
    best=current=verify_and_score_ir(ir)
    top=program
    Path(args.output).write_text(ir)
    rng=random.Random(args.seed)
    start=time.monotonic()
    seen=set()
    counts=Counter()
    print('start',best,flush=True)
    while time.monotonic()-start<args.seconds:
        for trial in rewrites(program,args.tile,rng,180):
            if time.monotonic()-start>=args.seconds:
                break
            key=tuple(trial.ops),trial.outputs
            if key in seen:
                continue
            seen.add(key)
            counts['checked']+=1
            slack=2 if counts['checked']%7==0 else 1
            ir,cost,exact=measure(trial,cutoff=current+slack,limit=.18)
            if not ir:
                continue
            if cost<best:
                best,top=cost,trial
                Path(args.output).write_text(ir)
                print('best',best,exact,dict(counts),flush=True)
            if cost<current or rng.random()<.35:
                current,program=cost,trial
                counts['accepted']+=1
                break
        else:
            current,program=best,top
    print('done',best,dict(counts),flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('tile',type=int)
    parser.add_argument('source')
    parser.add_argument('output')
    parser.add_argument('--seed',type=int,default=253)
    parser.add_argument('--seconds',type=float,default=80)
    run(parser.parse_args())
