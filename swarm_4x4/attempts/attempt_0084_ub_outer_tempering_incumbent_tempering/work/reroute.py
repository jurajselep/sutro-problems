from search import *
from bundle import active_set

def alternatives(prog):
    active=active_set(prog)
    rep={v:v for v in range(32)}
    aliases=defaultdict(list)
    for v in range(32):
        aliases[v].append(v)
    for op in prog.ops:
        if op.code=='copy':
            rep[op.dest]=rep.get(op.srcs[0],op.srcs[0])
            aliases[rep[op.dest]].append(op.dest)
    reads=defaultdict(list)
    for i,op in enumerate(prog.ops):
        for arg,s in enumerate(op.srcs):
            reads[rep.get(s,s)].append((i,arg,s))
    for root,group in aliases.items():
        if len(group)<2 or not active.intersection(group):
            continue
        eligible=[]
        for i,arg,s in reads[root]:
            op=prog.ops[i]
            choices=[v for v in group if v<op.dest]
            if len(choices)>1:
                eligible.append((i,arg,s,choices))
        if not eligible:
            continue
        for v in group:
            positions=[(i,arg,s) for i,arg,s,choices in eligible if v in choices and v!=s]
            for width in range(1,len(positions)+1):
                for start in range(len(positions)-width+1):
                    selected=positions[start:start+width]
                    patched={}
                    for i,arg,s in selected:
                        args=patched.setdefault(i,list(prog.ops[i].srcs))
                        args[arg]=v
                    ops=prog.ops.copy()
                    for i,args in patched.items():
                        op=ops[i]
                        ops[i]=SSAOp(op.code,op.dest,tuple(args))
                    yield (root,v,selected),SSAProgram(ops,prog.outputs)

def run(source,seed,seconds):
    rng=random.Random(seed)
    prog,_=parse_ir_to_ssa(Path(source).read_text())
    ir,best,exact=measure(prog,limit=5)
    path=Path(f'work/reroute_{seed}.ir')
    path.write_text(ir)
    print('seed',best,exact,flush=True)
    start=time.monotonic()
    visited=set()
    tested=0
    while time.monotonic()-start<seconds:
        pool=list(alternatives(prog))
        rng.shuffle(pool)
        win=None
        for action,variant in pool:
            if time.monotonic()-start>seconds:
                break
            variant=canonicalize_ssa(variant)
            key=tuple(variant.ops),variant.outputs
            if key in visited:
                continue
            visited.add(key)
            tested+=1
            ir,score,exact=measure(variant,cutoff=best,limit=.45)
            if ir and score<best:
                best=score
                win=variant
                path.write_text(ir)
                print('best',best,exact,action,breakdown(ir),flush=True)
        if win is None:
            break
        prog=win
    print('done',best,'trials',tested,flush=True)
if __name__=='__main__':
    run(sys.argv[1],int(sys.argv[2]),float(sys.argv[3]))
