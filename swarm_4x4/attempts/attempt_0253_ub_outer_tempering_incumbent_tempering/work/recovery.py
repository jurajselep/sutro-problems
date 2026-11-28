"""Try replacing captures with recovery of an original input from a tile form."""
from collections import Counter,defaultdict
import argparse
from pathlib import Path
import random
import time
from probe import measure
from search import SSAOp, SSAProgram, canonicalize_ssa, parse_ir_to_ssa, verify_and_score_ir

def alternatives(program):
    ops=program.ops
    deps={v:{v:1} for v in range(32)}
    positions={op.dest:i for i,op in enumerate(ops)}
    consumers=defaultdict(list)
    for op in ops:
        for src in op.srcs:
            consumers[src].append(positions[op.dest])
        if all(s in deps for s in op.srcs) and op.code!='mul':
            p=Counter(deps[op.srcs[0]])
            if op.code=='add':
                p.update(deps[op.srcs[1]])
            if op.code=='sub':
                p.subtract(deps[op.srcs[1]])
            deps[op.dest]={v:c for v,c in p.items() if c}
    aliases=defaultdict(list)
    forms=[]
    for v,poly in deps.items():
        if len(poly)==1:
            root,coeff=next(iter(poly.items()))
            if coeff==1:
                aliases[root].append(v)
        if len(poly)==2 and set(poly.values())<={-1,1}:
            forms.append((v,poly))
    for op in ops:
        if op.code!='copy' or op.dest not in deps or len(deps[op.dest])!=1:
            continue
        captured,sign=next(iter(deps[op.dest].items()))
        if sign!=1:
            continue
        index=positions[op.dest]
        limit=min(consumers[op.dest])
        for v,poly in forms:
            if captured not in poly or positions[v]>=limit:
                continue
            other=next(s for s in poly if s!=captured)
            for plain in aliases[other]:
                available=max(positions[v],positions.get(plain,-1))+1
                if available>limit:
                    continue
                if poly[captured]==1:
                    code='sub' if poly[other]==1 else 'add'
                    src=(v,plain)
                elif poly[other]==1:
                    code='sub'
                    src=(plain,v)
                else:
                    continue
                for slot in range(available,limit+1):
                    if abs(slot-index)>12:
                        continue
                    replacement=SSAOp(code,op.dest,src)
                    moved=[node for node in ops[:slot] if node!=op]+[replacement]
                    moved.extend(node for node in ops[slot:] if node!=op)
                    yield canonicalize_ssa(SSAProgram(moved,program.outputs))

def main(args):
    source=Path(args.source).read_text()
    prog,_=parse_ir_to_ssa(source)
    best=verify_and_score_ir(source)
    initial=best
    stats=Counter()
    options=list(alternatives(prog))
    random.Random(args.seed).shuffle(options)
    start=time.monotonic()
    Path(args.output).write_text(source)
    print('start',best,len(options),flush=True)
    for trial in options:
        if time.monotonic()-start>=args.seconds:
            break
        stats['checked']+=1
        ir,cost,exact=measure(trial,limit=.35)
        if ir:
            stats['scored']+=1
            if stats['scored']==1 or cost<stats['best_variant']:
                stats['best_variant']=cost
            if cost<best:
                best=cost
                Path(args.output).write_text(ir)
                print('best',cost,exact,flush=True)
    print('done',initial,best,dict(stats),flush=True)

if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('source')
    parser.add_argument('output')
    parser.add_argument('--seed',type=int,default=25361)
    parser.add_argument('--seconds',type=float,default=75)
    main(parser.parse_args())
