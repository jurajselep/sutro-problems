"""Enumerate exact alternative parents for tile linear forms in their live context."""
from carry505 import *

def variants(prog,rng):
    vectors=algebra(prog)
    slots={o.dest:i for i,o in enumerate(prog.ops)}
    reads=collections.defaultdict(list)
    for i,o in enumerate(prog.ops):
        for s in o.srcs:
            reads[s].append(i)
    forms={v:vec for v,vec in vectors.items() if vec and min(dict(vec))<32}
    by_form=collections.defaultdict(list)
    for v,vec in forms.items():
        by_form[vec].append(v)
    for i,o in enumerate(prog.ops):
        v=o.dest
        if v not in forms or len(forms[v])<2 or o.code=='copy':
            continue
        bound=min(reads[v])
        if len(reads[v])==1 and prog.ops[bound].code=='copy':
            continue
        for a,x in forms.items():
            if a==v or slots.get(a,-1)>=bound:
                continue
            for code,diff in (('add',addvec(forms[v],x,-1)),('sub',addvec(x,forms[v],-1))):
                for b in by_form.get(diff,()):
                    if b==v or slots.get(b,-1)>=bound or (code=='add' and a>b):
                        continue
                    if code==o.code and ((a,b)==o.srcs or (code=='add' and (b,a)==o.srcs)):
                        continue
                    start=max(slots.get(a,-1),slots.get(b,-1))+1
                    cuts={start,bound,min(max(i,start),bound)}
                    for s in (a,b):
                        cuts.update(p+d for p in reads[s] for d in (0,1) if start<=p+d<=bound)
                    if bound-start<25:
                        cuts.update(range(start,bound+1))
                    for p in sorted(cuts):
                        yield v,i,p,SSAOp(code,v,(a,b))

def move_variants(prog,rng):
    changes=list(variants(prog,rng))
    plans=[(c,) for c in changes]
    if changes:
        for c in changes:
            for _ in range(3):
                d=rng.choice(changes)
                if c[0]!=d[0] and not (c[0] in d[3].srcs or d[0] in c[3].srcs):
                    plans.append((c,d))
    rng.shuffle(plans)
    for plan in plans:
        gone={i for v,i,p,o in plan}
        insertions=collections.defaultdict(list)
        for v,i,p,o in plan:
            insertions[p].append(o)
        out=[]
        for i,o in enumerate(prog.ops):
            out.extend(insertions[i])
            if i not in gone:
                out.append(o)
        out.extend(insertions[len(prog.ops)])
        yield canonicalize_ssa(SSAProgram(out,prog.outputs)),plan

def search(args):
    then=time.monotonic()
    rng=random.Random(args.seed)
    raw=Path(args.start).read_text()
    prog,_=parse_ir_to_ssa(raw)
    best=verify_and_score_ir(raw)
    Path(args.out).write_text(raw)
    seen=set()
    trials=0
    while time.monotonic()-then<args.seconds:
        prior=best
        for p,plan in move_variants(prog,rng):
            if time.monotonic()-then>=args.seconds:
                break
            trials+=1
            if tuple(p.ops) in seen:
                continue
            seen.add(tuple(p.ops))
            ass,cost,exact=solve_tier_exact(p,cutoff=best,time_limit=.11)
            if not exact or ass is None:
                continue
            raw=emit_ir_from_ssa(p,ass)
            assert verify_and_score_ir(raw)==cost
            best,prog=cost,p
            Path(args.out).write_text(raw)
            print('best',best,trials,len(seen),plan,breakdown(raw),flush=True)
        if prior==best:
            break
    print('done',trials,len(seen),best,flush=True)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('start')
    p.add_argument('out')
    p.add_argument('--seconds',type=float,default=70)
    p.add_argument('--seed',type=int,default=505)
    search(p.parse_args())
