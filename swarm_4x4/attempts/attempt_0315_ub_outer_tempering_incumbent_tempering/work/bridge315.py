import argparse
from collections import defaultdict
from recover315 import algebra,signature
from seam315 import profile
from probe315 import *

def bridge_map(vector,vectors,positions,deadline,allowed):
    result=defaultdict(list)
    for x in allowed:
        if positions[x]>=deadline:
            continue
        for closure,sx in (('add',-1),('sub_right',1),('sub_left',1)):
            # u = v-x, u = v+x, or u = x-v.
            u=Counter({k:(-c if closure=='sub_left' else c) for k,c in vector.items()})
            u.update({k:sx*c for k,c in vectors[x].items()})
            if u:
                key=signature(u)
                if 1<len(key)<=5 and all(abs(c)==1 for _,c in key):
                    result[key].append((x,closure))
    return result

def two_source(bridge, vectors,aliases,allowed,positions,deadline):
    target=dict(bridge)
    legal=set(allowed)
    for a in allowed:
        if positions[a]>=deadline:
            continue
        av=vectors[a]
        plus=Counter(target)
        plus.subtract(av)
        minus=Counter(av)
        minus.subtract(target)
        for code,delta in (('add',plus),('sub',minus)):
            for b in aliases.get(signature(delta),()):
                if b not in legal or positions[b]>=deadline or (code=='add' and b<a):
                    continue
                yield code,a,b

def rebuild(prog,pair,links,recipe,policy,rng):
    core=[o for o in prog.ops if o.dest not in pair]
    pos={o.dest:i for i,o in enumerate(core)}
    fresh=1000
    code,a,b=recipe
    floor=max(pos.get(a,-1),pos.get(b,-1))+1
    deadlines={v:next((i for i,o in enumerate(core) if v in o.srcs),len(core)) for v in pair}
    if floor>min(deadlines.values()):
        return
    slots=defaultdict(list)
    if policy==0:
        at=floor
    elif policy==1:
        at=min(deadlines.values())
    else:
        at=rng.randint(floor,min(deadlines.values()))
    slots[at].append(SSAOp(code,fresh,(a,b)))
    for v,(x,closure) in zip(pair,links):
        begin=max(at,pos.get(x,-1)+1)
        end=deadlines[v]
        if begin>end:
            return
        dest_at=rng.choice((begin,begin,end,rng.randint(begin,end)))
        args=(x,fresh) if closure=='sub_left' else (fresh,x)
        slots[dest_at].append(SSAOp('add' if closure=='add' else 'sub',v,args))
    seq=[o for i in range(len(core)+1) for o in slots[i]+core[i:i+1]]
    return canonicalize_ssa(SSAProgram(seq,prog.outputs))

def options(prog,hot,rng):
    vectors,aliases,uses,positions=algebra(prog)
    taint={}
    for o in prog.ops:
        taint[o.dest]={o.dest}.union(*(taint.get(v,set()) for v in o.srcs))
    targets=[o.dest for o in prog.ops if o.dest in hot and o.code in ('add','sub') and o.dest not in prog.outputs and uses[o.dest]]
    pairs=list(it.combinations(targets,2))
    rng.shuffle(pairs)
    for pair in pairs:
        v,w=pair
        if v in taint[w] or w in taint[v]:
            continue
        domain=min(vectors[v])<32
        if domain!=(min(vectors[w])<32):
            continue
        deadlines=[uses[d][0][0] for d in pair]
        allowed=[x for x,vec in vectors.items() if vec and (min(vec)<32)==domain and not (set(pair)&taint.get(x,set()))]
        L,R=[bridge_map(vectors[d],vectors,positions,end,allowed) for d,end in zip(pair,deadlines)]
        bridges=sorted(L.keys()&R.keys())
        rng.shuffle(bridges)
        for bridge in bridges:
            for triple in two_source(bridge,vectors,aliases,allowed,positions,min(deadlines)):
                for links in it.product(L[bridge],R[bridge]):
                    if triple[0]=='add' and set(triple[1:])=={links[0][0],links[1][0]}:
                        continue
                    for policy in (0,1,2):
                        plan=rebuild(prog,pair,links,triple,policy,rng)
                        if plan:
                            yield plan,(pair,links,triple,bridge)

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
        for p,detail in options(prog,hot,rng):
            if time.monotonic()-begin>=args.seconds:
                break
            key=tuple(p.ops)
            if key in seen:
                continue
            seen.add(key)
            ir,cost,exact=measure(p,cutoff=best-1,limit=.30)
            if ir:
                best,prog=cost,p
                print('best',best,'traces',len(seen),'exact',exact,'bridge',detail,flush=True)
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
    p.add_argument('--seconds',type=int,default=60)
    p.add_argument('--seed',type=int,default=315)
    main(p.parse_args())
