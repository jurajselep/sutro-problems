import argparse
from collections import defaultdict
from probe315 import *

def archives(prog):
    raw=dict(enumerate(range(32)))
    copies=defaultdict(set)
    readers=defaultdict(list)
    for op in prog.ops:
        if op.code=='copy' and op.srcs[0] in raw:
            src=raw[op.srcs[0]]
            raw[op.dest]=src
            copies[src].add(op.dest)
        else:
            for j,v in enumerate(op.srcs):
                if v in raw:
                    readers[raw[v]].append((op.dest,j))
    return copies,readers

def allocate_windows(prog,value,copies,readers,rng):
    obsolete=copies[value]
    core=[op for op in prog.ops if op.dest not in obsolete]
    positions={o.dest:i for i,o in enumerate(core)}
    accesses=readers[value]
    n=len(accesses)
    tags=[positions[v] for v,j in accesses]
    variants=[]
    for mask in range(1<<n):
        group=[i for i in range(n) if mask&(1<<i)]
        if len(group)<2 and group and not obsolete:
            continue
        if not group:
            variants.append(())
            continue
        first=tags[group[0]]
        previous=tags[group[0]-1]+1 if group[0] else 0
        anchors={max(0,first-off) for off in (0,1,2,4,8,15)}
        anchors.add(previous)
        if obsolete:
            anchors.update(sum(o.dest<c for o in core) for c in obsolete)
        variants.extend(((gap,tuple(group)),) for gap in anchors if gap<=first)
    # Two disjoint cheap residency windows with a potential copy-to-copy handoff.
    for a,b,c,d in it.combinations(range(n+2),4):
        if not (a<b<=c-1<d-1<=n):
            continue
        if b-a+d-c<4:
            continue
        left=tuple(range(a,b))
        right=tuple(range(c-1,d-1))
        for late in (0,1):
            variants.append(((max(0,tags[left[0]]-late),left),(tags[right[0]],right)))
    rng.shuffle(variants)
    for variant in variants:
        for chain in (False,True) if len(variant)==2 else (False,):
            slot=defaultdict(list)
            routing={}
            source=value
            for serial,(gap,group) in enumerate(variant):
                dest=1000+serial
                slot[gap].append(SSAOp('copy',dest,(source,)))
                for index in group:
                    routing[accesses[index]]=dest
                if chain:
                    source=dest
            result=[]
            for i,o in enumerate(core):
                result.extend(slot[i])
                args=tuple(routing.get((o.dest,j),value) if v in obsolete or v==value else v for j,v in enumerate(o.srcs))
                result.append(SSAOp(o.code,o.dest,args))
            yield canonicalize_ssa(SSAProgram(result,prog.outputs))

def main(args):
    src=Path(args.source).read_text()
    prog,_=parse_ir_to_ssa(src)
    best=verify_and_score_ir(src)
    Path(args.output).write_text(src)
    tile=tiles[args.tile]
    rows,inner,cols,_=tile
    relevant=[4*i+k for i,k in it.product(rows,inner)]+[16+4*k+j for k,j in it.product(inner,cols)]
    others=[v for v in range(32) if v not in relevant]
    rng=random.Random(args.seed)
    begin=time.monotonic()
    seen=set()
    hits=[]
    while time.monotonic()-begin<args.seconds:
        state=best
        rng.shuffle(relevant)
        rng.shuffle(others)
        copies,readers=archives(prog)
        for v in relevant+others:
            if time.monotonic()-begin>=args.seconds:
                break
            for p in allocate_windows(prog,v,copies,readers,rng):
                if time.monotonic()-begin>=args.seconds:
                    break
                key=tuple(p.ops)
                if key in seen:
                    continue
                seen.add(key)
                ir,cost,exact=measure(p,cutoff=best-1,limit=.20)
                if ir:
                    best,prog=cost,p
                    hits.append(v)
                    print('best',best,'value',v,'traces',len(seen),'exact',exact,flush=True)
                    Path(args.output).write_text(ir)
                    break
            if best<state:
                break
        if best==state:
            break
    print('done',best,'traces',len(seen),'improved inputs',hits,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('tile',type=int)
    p.add_argument('source')
    p.add_argument('output')
    p.add_argument('--seconds',type=int,default=90)
    p.add_argument('--seed',type=int,default=315)
    main(p.parse_args())
