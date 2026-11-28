"""Resynthesize mixed four- and five-leaf decoder trees, with each
exterior product and its copy eligible for independent retiming."""
import argparse
from release440 import place
from cuts440 import analyze
from splice440 import *

def rewrite(p, idx, rng, info):
    hot,users,owner,chosen=info
    definitions={o.dest:o for o in p.ops}
    candidates=[]
    hotset=set(hot)
    for root in hot:
        if definitions[root].code not in ('add','sub'):
            continue
        partial=[(root,1)]
        frees=[]
        while len(partial)<5:
            eligible=[(j,v,s) for j,(v,s) in enumerate(partial)
                      if v>=32 and definitions[v].code in ('add','sub') and
                      (v==root or (len(users[v])==1 and v not in p.outputs))]
            if not eligible:
                break
            j,v,s=rng.choice(eligible)
            o=definitions[v]
            a,b=o.srcs
            partial[j:j+1]=[(a,s),(b,s if o.code=='add' else -s)]
            frees.append(v)
            exterior=[x for x,_ in partial if x not in hotset and
                      x>=32 and definitions[x].code=='mul']
            if len(partial)>=4 and exterior and any(x in hotset for x,_ in partial):
                candidates.append((list(partial),list(frees),exterior))
    if not candidates:
        return
    leaves,free,ext=rng.choice(candidates)
    root=free.pop(0)
    rng.shuffle(free)
    alternatives={}
    def build(leaves,dest=None):
        if len(leaves)==1:
            return leaves[0]
        rng.shuffle(leaves)
        k=rng.choice((len(leaves)//2,1,len(leaves)-1))
        x,s=build(leaves[:k])
        y,t=build(leaves[k:])
        d=free.pop() if dest is None else dest
        if s==t:
            alternatives[d]=SSAOp('add',d,(x,y))
            return d,s
        alternatives[d]=SSAOp('sub',d,(x,y) if s==1 else (y,x))
        return d,1
    _,sgn=build(leaves,root)
    if sgn<0:
        return
    focus=set(alternatives)
    for v in ext:
        if rng.random()<.8:
            focus.add(v)
            copies=[s for s in definitions[v].srcs if s>=32 and s in owner]
            if copies:
                focus.add(rng.choice(copies))
    return place(p,focus,alternatives,rng)

def main(args):
    raw=Path(args.source).read_text()
    best=verify_and_score_ir(raw)
    p,_=parse_ir_to_ssa(raw)
    rng=random.Random(args.seed)
    elite=[(best,p,analyze(p,args.tile))]
    begin=time.monotonic()
    seen=set()
    generated=0
    accepted=0
    while time.monotonic()-begin<args.seconds:
        score,old,info=rng.choice(elite[:min(len(elite),8)] if rng.random()<.85 else elite)
        p=rewrite(old,args.tile,rng,info)
        generated+=1
        if p is None or tuple(p.ops) in seen:
            continue
        seen.add(tuple(p.ops))
        ir,cost,exact=measure(p,cutoff=min(best+5,score+4),limit=.26)
        if not ir:
            continue
        accepted+=1
        if cost<best:
            best=cost
            Path(args.result).write_text(ir)
            print('best',best,'traces',len(seen),'exact',exact,flush=True)
        elite.append((cost,p,analyze(p,args.tile)))
        elite.sort(key=lambda x:x[0])
        if len(elite)>26:
            del elite[rng.randrange(12,len(elite))]
    print('done',best,'traces',len(seen),'generated',generated,'accepted',accepted,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('tile',type=int)
    p.add_argument('source')
    p.add_argument('result')
    p.add_argument('--seconds',type=float,default=80)
    p.add_argument('--seed',type=int,default=440)
    main(p.parse_args())
