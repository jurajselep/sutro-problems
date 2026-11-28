"""Enumerate reassociations across the boundary of the fused decoder."""
import argparse
from packet377 import *

def rotations(prog,tile,reorder,rng):
    defs,users,hot,_=model(prog,tile)
    opcodes={'add','sub'}
    targets=[o for o in prog.ops if o.dest in hot and o.code in opcodes]
    rng.shuffle(targets)
    for parent in targets:
        for operand,mid in enumerate(parent.srcs):
            if mid not in defs or len(users[mid])!=1 or mid in prog.outputs:
                continue
            child=defs[mid]
            if child.code not in opcodes:
                continue
            stem = int(parent.code=='add' or operand==0)*2-1
            signs=(stem,stem*(1 if child.code=='add' else -1),
                   -1 if parent.code=='sub' and operand==0 else 1)
            leaves=child.srcs+(parent.srcs[1-operand],)
            if len(set(leaves))!=3:
                continue
            others=[o for o in prog.ops if o!=child and o!=parent]
            where={o.dest:j for j,o in enumerate(others)}
            parent_deadline=min((where[v] for v in users[parent.dest]), default=len(others))
            original=sum(o.dest<parent.dest for o in others)
            for i,j in ((0,2),(1,2),(0,1)):
                k=3-i-j
                a,b=leaves[i],leaves[j]
                sa,sb,sc=signs[i],signs[j],signs[k]
                if sa != sb:
                    for orientation in (1,-1):
                        x,y = (a,b) if sa==orientation else (b,a)
                        yield from layout(others,where,original,parent_deadline,prog,
                                          SSAOp('sub',mid,(x,y)),orientation,leaves[k],sc,parent.dest,reorder)
                else:
                    yield from layout(others,where,original,parent_deadline,prog,
                                      SSAOp('add',mid,(a,b)),sa,leaves[k],sc,parent.dest,reorder)

def layout(rest,pos,original,deadline,prog,child,child_sign,z,z_sign,parent,reorder):
    if child_sign==z_sign==-1:
        return
    if child_sign==z_sign:
        root=SSAOp('add',parent,(child.dest,z))
    elif child_sign==1:
        root=SSAOp('sub',parent,(child.dest,z))
    else:
        root=SSAOp('sub',parent,(z,child.dest))
    begin=max(pos.get(s,-1)+1 for s in child.srcs)
    floor=max(begin,pos.get(z,-1)+1)
    if floor>deadline:
        return
    targets={max(floor,min(deadline,original))}
    if reorder:
        targets.update((floor,deadline))
    for root_pos in sorted(targets):
        for child_pos in sorted(set((begin,root_pos,(begin+root_pos)//2))):
            ops=rest[:child_pos]+[child]+rest[child_pos:root_pos]+[root]+rest[root_pos:]
            yield canonicalize_ssa(SSAProgram(ops,prog.outputs))

def main(args):
    src=Path(args.source).read_text()
    best=verify_and_score_ir(src)
    prog,_=parse_ir_to_ssa(src)
    out=Path(args.output)
    out.write_text(src)
    rng=random.Random(args.seed)
    seen=set()
    begin=time.monotonic()
    frontier=[(best,prog)]
    while frontier and time.monotonic()-begin<args.seconds:
        _,source=frontier.pop(0)
        for q in rotations(source,tiles[args.tile],True,rng):
            key=tuple(q.ops)
            if key in seen:
                continue
            seen.add(key)
            if time.monotonic()-begin>=args.seconds:
                break
            ir,cost,exact=measure(q,cutoff=best+2,limit=.40)
            if ir:
                if cost<best:
                    best=cost
                    out.write_text(ir)
                    print('best',best,'traces',len(seen),'exact',exact,flush=True)
                    frontier=[(s,p) for s,p in frontier if s<=best]
                if cost<=best+1:
                    frontier.append((cost,q))
                    frontier.sort(key=lambda p:p[0])
                    del frontier[15:]
    print('done',best,'traces',len(seen),flush=True)

if __name__=='__main__':
    a=argparse.ArgumentParser()
    a.add_argument('tile',type=int)
    a.add_argument('source')
    a.add_argument('output')
    a.add_argument('--seed',type=int,default=377)
    a.add_argument('--seconds',type=float,default=90)
    main(a.parse_args())
