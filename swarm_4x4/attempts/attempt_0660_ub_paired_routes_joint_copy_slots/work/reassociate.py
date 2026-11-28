"""Reassociate terminal reductions carrying a Winograd block contribution."""
import argparse
from collections import Counter
from probe import *
from search import bake,fingerprint,load_ir

def reductions(data):
    ops,hints,out=data
    linear=[True]*32
    encoded=[False]*32
    readers=Counter(out)
    for v,(op,src) in enumerate(ops,32):
        readers.update(src)
        is_linear=op!='mul' and all(linear[u] for u in src)
        linear.append(is_linear)
        encoded.append((is_linear and op!='copy') or any(encoded[u] for u in src))
    for p in range(32,len(hints)):
        op,src=ops[p-32]
        if op not in ('add','sub') or linear[p] or not encoded[p]:continue
        for j,v in enumerate(src):
            if v<32 or readers[v]!=1 or linear[v]:continue
            child,inner=ops[v-32]
            if child not in ('add','sub'):continue
            rest=src[1-j]
            sign_v=-1 if op=='sub' and j==1 else 1
            sign_rest=-1 if op=='sub' and j==0 else 1
            signed=((inner[0],sign_v),(inner[1],sign_v if child=='add' else -sign_v),
                    (rest,sign_rest))
            for keep in (0,1):
                pair=[signed[keep],signed[2]]
                other,s=signed[1-keep]
                pair.sort(key=lambda item:-item[1])
                (a,sa),(b,sb)=pair
                if sa==sb==-1 and s==-1:continue
                inner_op='add' if sa==sb else 'sub'
                outer_op='add' if sa==s else 'sub'
                outer_src=(v,other) if sa==1 else (other,v)
                new_ops=list(ops)
                new_ops[v-32]=(inner_op,(a,b))
                new_ops[p-32]=(outer_op,outer_src)
                order=[i for i in range(32,len(hints)) if i!=v]
                pos={i:j for j,i in enumerate(order)}
                early=max(pos.get(a,-1),pos.get(b,-1))+1
                late=pos[p]
                assert early<=late
                for j in sorted({early,min(late,max(early,v-32)),late}):
                    yield bake((new_ops,hints,out),order[:j]+[v]+order[j:])

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--seeds',nargs='+',required=True)
    p.add_argument('--rounds',type=int,default=6)
    p.add_argument('--beam',type=int,default=24)
    p.add_argument('--baseline',type=int,default=718)
    p.add_argument('--label',default='reassociate')
    args=p.parse_args()
    t=perf_counter()
    seeds=[]
    for name in args.seeds:
        path=Path(name)
        seeds.extend([load_ir(path)] if path.suffix=='.ir' else json.loads(path.read_text()))
    evaluate=packing()
    setup=perf_counter()-t
    t=perf_counter()
    seen={fingerprint(d) for d in seeds}
    repeated=0
    total=0
    prune=0
    beam=seeds
    finalists=[]
    for r in range(args.rounds):
        new=[]
        for data in beam:
            for trial in reductions(data):
                key=fingerprint(trial)
                if key in seen:
                    repeated+=1
                    continue
                seen.add(key)
                total+=1
                floor=evaluate(lives(trial))
                if floor>=args.baseline:
                    prune+=1
                    continue
                new.append((floor,total,trial))
        if not new:break
        new.sort(key=lambda row:row[:2])
        beam=[x[2] for x in new[:args.beam]]
        finalists.extend(new[:args.beam])
        print(dict(round=r+1,round_min=new[0][0],unique=total,repeated=repeated,pruned=prune),flush=True)
    screen=perf_counter()-t
    print(dict(setup_seconds=setup,screen_seconds=screen,unique=total,repeated=repeated,
               unique_per_second=total/screen,pruned=prune),flush=True)
    best=args.baseline
    t=perf_counter()
    checks=0
    symbolic=0
    ordered=sorted(finalists,key=lambda row:row[:2])[:48]
    (w/(args.label+'-seeds.json')).write_text(json.dumps([data for _,_,data in ordered]))
    for floor,_,trial in ordered:
        if floor>=best:break
        _,hint=allocate(trial,1)
        score,addr=exact(trial,hint)
        assert floor<=score
        ir=render(trial,addr)
        ts=perf_counter()
        assert score_4x4(ir)==score
        symbolic+=perf_counter()-ts
        checks+=1
        print(dict(floor=floor,exact=score),flush=True)
        if score<best:
            best=score
            (w/(args.label+'.ir')).write_text(ir)
    print(dict(best=best,full_checks=checks,full_seconds=perf_counter()-t,symbolic_seconds=symbolic),flush=True)

if __name__=='__main__':
    main()
