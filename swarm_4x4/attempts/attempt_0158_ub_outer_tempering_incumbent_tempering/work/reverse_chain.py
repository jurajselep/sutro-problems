"""Search both bridge directions of shared Winograd operand forms."""
from reassociate import *
from collections import defaultdict

def graph_options(prog):
    coeffs={v:{v:1} for v in range(32)}
    aliases=defaultdict(list)
    for v in range(32):
        aliases[((v,1),)].append(v)
    forms=[]
    for op in prog.ops:
        if op.code=='mul' or not all(s in coeffs for s in op.srcs):
            continue
        cs=Counter(coeffs[op.srcs[0]])
        if op.code=='add':
            cs.update(coeffs[op.srcs[1]])
        if op.code=='sub':
            cs.subtract(coeffs[op.srcs[1]])
        cs={v:c for v,c in cs.items() if c}
        coeffs[op.dest]=cs
        aliases[tuple(sorted(cs.items()))].append(op.dest)
        if op.code in ('add','sub'):
            forms.append(op)
    options={}
    for op in forms:
        if len(coeffs[op.dest]) not in (2,3):
            continue
        for word in range(32):
            sig=((word,1),)
            for sign in (1,-1):
                delta=Counter(coeffs[op.dest])
                delta[word]-=sign
                simplified=tuple(sorted((v,c) for v,c in delta.items() if c))
                if len(simplified) not in (2,3) or len(simplified)==len(coeffs[op.dest]):
                    continue
                for polarity in (1,-1):
                    bridge=tuple((v,polarity*c) for v,c in simplified)
                    for s,a in it.product(aliases.get(bridge,()),aliases[sig]):
                        if polarity==sign==1:
                            alt=SSAOp('add',op.dest,(s,a))
                        elif polarity==1:
                            alt=SSAOp('sub',op.dest,(s,a))
                        elif sign==1:
                            alt=SSAOp('sub',op.dest,(a,s))
                        else:
                            continue
                        if alt.srcs==op.srcs or (op.code==alt.code=='add' and alt.srcs==op.srcs[::-1]):
                            continue
                        options.setdefault(op.dest,set()).add(alt)
    return options

def valid_graph(ops, sources, rng):
    ops=[o for o in ops if o.dest not in {s.dest for s in sources}]
    pending=list(sources)
    while pending:
        ids={o.dest for o in pending}
        ready=[o for o in pending if not (set(o.srcs)&ids)]
        if not ready:
            return
        op=rng.choice(ready)
        loc={o.dest:i for i,o in enumerate(ops)}
        first=max(loc.get(s,-1) for s in op.srcs)+1
        last=next((i for i,o in enumerate(ops) if op.dest in o.srcs),len(ops))
        if first>last:
            return
        index=rng.choice((first,last,rng.randint(first,last)))
        ops.insert(index,op)
        pending.remove(op)
    return ops

def run(path,seed,seconds):
    start=time.monotonic()
    rng=random.Random(seed)
    prog,_=parse_ir_to_ssa(Path(path).read_text())
    best=verify_and_score_ir(Path(path).read_text())
    orig=best
    best_ops=prog.ops
    options=graph_options(prog)
    print('graphs',options,flush=True)
    variants=[trial for k in (1,2,3) for subset in it.combinations(options,k)
              for trial in it.product(*(sorted(options[v],key=repr) for v in subset))]
    seen=set()
    stats=Counter()
    if not variants:
        return
    while time.monotonic()-start<seconds:
        batch=variants.copy()
        rng.shuffle(batch)
        start_count=len(seen)
        for alt in batch:
            if time.monotonic()-start>=seconds:
                break
            ops=valid_graph(best_ops,alt,rng)
            if ops is None:
                continue
            canonical=canonicalize_ssa(SSAProgram(ops,prog.outputs))
            key=tuple(canonical.ops),canonical.outputs
            if key in seen:
                continue
            seen.add(key)
            stats['tested']+=1
            ir,cost,exact=measure(canonical,cutoff=best,limit=.45)
            if ir and cost<best:
                best,best_ops=cost,ops
                stats['improved']+=1
                Path(f'work/reverse{seed}.ir').write_text(ir)
                print('best',best,exact,alt,dict(stats),flush=True)
        if len(seen)==start_count:
            stats['stalled']+=1
            if stats['stalled']>=12:
                break
    print('done',orig,best,dict(stats),flush=True)

if __name__=='__main__':
    run(sys.argv[1],int(sys.argv[2]),float(sys.argv[3]))
