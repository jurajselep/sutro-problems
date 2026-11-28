from search import *
import json

def load(tile_idx,kind,config):
    flips,p,r=json.loads(Path(config).read_text())
    tile=sorted(tiles,key=lambda t:max(t[3])-min(t[3]))[tile_idx]
    old,new,_=prepare(tile,flips,kind)
    raw=schedule(old,new,p,{(v,s):d for v,s,d in r},canonical=False)
    return raw,tile,{op.dest for op in new}

def fuse(raw,tile,tags,modes):
    definitions={op.dest:op for op in raw.ops}
    replacements={}
    touched=set(tags)
    fresh=max(definitions)+1
    for root,mode in zip(tile[3],modes):
        if not mode:
            continue
        users=[op for op in raw.ops if root in op.srcs]
        if len(users)!=1 or users[0].code!='add':
            continue
        user=users[0]
        accum=next(s for s in user.srcs if s!=root)
        root_op=definitions[root]
        left,right=root_op.srcs
        if mode==1:
            first=SSAOp('add',fresh,(accum,left))
            second=SSAOp(root_op.code,user.dest,(fresh,right))
        else:
            first=SSAOp(root_op.code,fresh,(accum,right))
            second=SSAOp('add',user.dest,(fresh,left))
        replacements[user.dest]=(first,second)
        touched.update((fresh,user.dest))
        fresh+=1
    altered=[new for op in raw.ops for new in replacements.get(op.dest,(op,))]
    return prune(altered,raw.outputs),touched

def prune(ops,outputs):
    needed=set(outputs)
    kept=[]
    for op in reversed(ops):
        if op.dest in needed:
            kept.append(op)
            needed.update(op.srcs)
    return list(reversed(kept))

def run(tile_idx,kind,config,seed,seconds):
    raw,tile,tags=load(tile_idx,kind,config)
    rng=random.Random(seed)
    start=time.monotonic()
    count=Counter()
    best=10**9
    best_graph=None
    dest=Path(f'work/fuse_{seed}.ir')
    old_configs=list(it.product(range(3),repeat=4))
    for modes in old_configs:
        ops,touched=fuse(raw,tile,tags,modes)
        q=canonicalize_ssa(SSAProgram(ops,raw.outputs))
        ir,score,exact=measure(q,limit=.5)
        count['fusion']+=1
        count['exact']+=exact
        print('fusion',modes,score,exact,flush=True)
        if ir and score<best:
            best=score
            best_graph=(ops,touched,modes)
            dest.write_text(ir)
            print('best',best,exact,modes,breakdown(ir),flush=True)
    while time.monotonic()-start < seconds:
        current,touched,modes=best_graph
        score=best
        if rng.random()<.28:
            modes=list(modes)
            modes[rng.randrange(4)]=rng.randrange(3)
            current,touched=fuse(raw,tile,tags,modes)
            score=10**9
        for step in range(220):
            if time.monotonic()-start >= seconds: break
            idx=rng.choice([i for i,op in enumerate(current) if op.dest in touched or (op.code=='copy' and i>10)])
            q=current.copy()
            op=q.pop(idx)
            loc={o.dest:i for i,o in enumerate(q)}
            start_pos=max((loc.get(s,-1) for s in op.srcs),default=-1)+1
            end_pos=next((i for i,o in enumerate(q) if op.dest in o.srcs),len(q))
            if rng.random()<.18:
                homes={v:v for v in range(32)}
                for o in q:
                    if o.code=='copy' and o.srcs[0] in homes:
                        homes[o.dest]=homes[o.srcs[0]]
                linear=[s for s in op.srcs if s in homes]
                if not linear:
                    continue
                s=rng.choice(linear)
                aliases=[v for v,home in homes.items() if home==homes[s] and loc.get(v,-1)<end_pos and v!=s]
                if not aliases:
                    continue
                alias=rng.choice(aliases)
                op=SSAOp(op.code,op.dest,tuple(alias if x==s else x for x in op.srcs))
                start_pos=max(loc.get(s,-1) for s in op.srcs)+1
                pos=max(start_pos,min(end_pos,idx))
            else:
                n=rng.choice([1,2,3,5,8,13,21,34])
                pos=max(start_pos,min(end_pos,idx+rng.randint(-n,n)))
                if pos==idx:
                    continue
            q.insert(pos,op)
            p=canonicalize_ssa(SSAProgram(q,raw.outputs))
            ir,value,exact=measure(p,limit=.35)
            count['relocation']+=1
            count['exact']+=exact
            if ir and value<best:
                best=value
                best_graph=(q,touched,modes)
                dest.write_text(ir)
                print('best',best,exact,modes,breakdown(ir),flush=True)
            temp=3.4*(.08**(step/219))
            if value<=score or rng.random()<math.exp((score-value)/temp):
                current,score=q,value
    print('done',best,dict(count),flush=True)
if __name__=='__main__':
    tile,kind,config,seed,seconds=sys.argv[1:]
    run(int(tile),kind,config,int(seed),float(seconds))
