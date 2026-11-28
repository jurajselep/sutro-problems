import argparse
from collections import defaultdict
from seam315 import profile
from probe315 import *

def signature(vec):
    return tuple(sorted((v,c) for v,c in vec.items() if c))

def algebra(prog):
    vectors={i:{i:1} for i in range(32)}
    aliases=defaultdict(list)
    for i in vectors:
        aliases[signature(vectors[i])].append(i)
    uses=defaultdict(list)
    positions={i:-1 for i in range(32)}
    for i,o in enumerate(prog.ops):
        positions[o.dest]=i
        for j,v in enumerate(o.srcs):
            uses[v].append((i,j))
        if o.code=='mul':
            vec={o.dest:1}
        elif o.code=='copy':
            vec=vectors[o.srcs[0]]
        else:
            a,b=map(vectors.__getitem__,o.srcs)
            c=Counter(a)
            c.update({v:x if o.code=='add' else -x for v,x in b.items()})
            vec=dict(signature(c))
        vectors[o.dest]=vec
        aliases[signature(vec)].append(o.dest)
    return vectors,aliases,uses,positions

def recipes(target,algebraic,polarity):
    vectors,aliases,uses,pos=algebraic
    vec={v:polarity*c for v,c in vectors[target].items()}
    seen=set()
    for a in vectors:
        if a==target:
            continue
        av=vectors[a]
        if (min(av)<32)!=(min(vec)<32):
            continue
        for mode in range(3):
            delta=Counter(av if mode==1 else vec)
            if mode==0:
                delta.subtract(av)
            elif mode==1:
                delta.subtract(vec)
            else:
                delta.update(av)
            for b in aliases.get(signature(delta),()):
                if b==target:
                    continue
                o=SSAOp('add' if mode==0 else 'sub',1000,(min(a,b),max(a,b)) if mode==0 else (a,b) if mode==1 else (b,a))
                if o not in seen:
                    seen.add(o)
                    yield o,max(pos[a],pos[b])+1

def variants(prog,hot,rng,polarity):
    algebraic=algebra(prog)
    vectors,aliases,uses,pos=algebraic
    choices=[]
    for op in prog.ops:
        v=op.dest
        if (v not in hot or op.code not in ('add','sub')
                or v in prog.outputs or not uses[v] or not vectors[v]):
            continue
        eligible=[(i,j) for i,j in uses[v] if polarity==1 or
                  (prog.ops[i].code=='add' or (prog.ops[i].code=='sub' and j==1))]
        for o,ready in recipes(v,algebraic,polarity):
            if polarity==1 and o.code==op.code and o.srcs in (op.srcs,op.srcs[::-1] if o.code=='add' else op.srcs):
                continue
            for first in range(len(eligible)):
                suffix=eligible[first:]
                consumer=suffix[0][0]
                if ready>consumer:
                    continue
                slots={ready,consumer,max(ready,min(consumer,pos[v]))}
                for slot in slots:
                    for affected in (suffix,suffix[:1]) if len(suffix)>1 else (suffix,):
                        choices.append((v,o,slot,affected))
    rng.shuffle(choices)
    for v,o,slot,affected in choices:
        adjusted=list(prog.ops)
        for i,j in affected:
            instr=adjusted[i]
            srcs=list(instr.srcs)
            srcs[j]=o.dest
            code=instr.code
            if polarity<0:
                if code=='add':
                    srcs=[srcs[1-j],srcs[j]]
                    code='sub'
                else:
                    code='add'
            adjusted[i]=SSAOp(code,instr.dest,tuple(srcs))
        adjusted.insert(slot,o)
        detail=(v,o.srcs,slot,tuple(affected),signature(vectors[v]))
        yield canonicalize_ssa(SSAProgram(adjusted,prog.outputs)),detail

def main(args):
    src=Path(args.source).read_text()
    prog,_=parse_ir_to_ssa(src)
    best=verify_and_score_ir(src)
    Path(args.output).write_text(src)
    tile=tiles[args.tile]
    rng=random.Random(args.seed)
    begin=time.monotonic()
    seen=set()
    while time.monotonic()-begin<args.seconds:
        state=best
        _,hot,_=profile(prog,tile)
        for p,detail in variants(prog,hot,rng,args.polarity):
            if time.monotonic()-begin>=args.seconds:
                break
            key=tuple(p.ops)
            if key in seen:
                continue
            seen.add(key)
            ir,cost,exact=measure(p,cutoff=best-1,limit=.27)
            if ir:
                best,prog=cost,p
                print('best',best,'traces',len(seen),'exact',exact,'rewrite',detail,flush=True)
                Path(args.output).write_text(ir)
                break
        if best==state:
            break
    print('done',best,'traces',len(seen),flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('tile',type=int)
    p.add_argument('source')
    p.add_argument('output')
    p.add_argument('--seconds',type=int,default=80)
    p.add_argument('--seed',type=int,default=315)
    p.add_argument('--polarity',type=int,choices=(-1,1),default=1)
    main(p.parse_args())
