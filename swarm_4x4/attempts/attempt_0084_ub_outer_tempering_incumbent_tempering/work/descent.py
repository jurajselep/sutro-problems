from bundle import active_set
from stage import move_copy_candidates
from search import *

def neighbors(prog,radius):
    ops=prog.ops
    consumers=defaultdict(list)
    birth={op.dest:i for i,op in enumerate(ops)}
    for i,op in enumerate(ops):
        for v in op.srcs:
            consumers[v].append(i)
    active=active_set(prog)
    for i,op in enumerate(ops):
        if op.dest not in active:
            continue
        lo=max((birth.get(s,-1)+1 for s in op.srcs),default=0)
        hi=next(iter(consumers[op.dest]),len(ops))-1
        for j in range(max(lo,i-radius),min(hi,i+radius)+1):
            if j==i:
                continue
            reordered=ops.copy()
            reordered.pop(i)
            reordered.insert(j,op)
            yield ('move',i,j), SSAProgram(reordered,prog.outputs)
    yield from move_copy_candidates(prog)

def run(path,seed,seconds,radius):
    rng=random.Random(seed)
    prog,_=parse_ir_to_ssa(Path(path).read_text())
    ir,best,exact=measure(prog,limit=5)
    dest=Path(f'work/descent_{seed}.ir')
    dest.write_text(ir)
    begin=time.monotonic()
    print('seed',best,exact,flush=True)
    seen=set()
    counts=Counter()
    while time.monotonic()-begin<seconds:
        trials=list(neighbors(prog,radius))
        rng.shuffle(trials)
        won=None
        for act,n in trials:
            if time.monotonic()-begin>=seconds:
                break
            n=canonicalize_ssa(n)
            key=tuple(n.ops),n.outputs
            if key in seen: continue
            seen.add(key)
            counts[act[0]]+=1
            ir,score,exact=measure(n,cutoff=best,limit=.4)
            if ir and score<best:
                best=score
                won=n
                dest.write_text(ir)
                print('best',score,exact,act,breakdown(ir),flush=True)
                break
        if won is None: break
        prog=won
    print('done',best,dict(counts),flush=True)
if __name__=='__main__':
    run(sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),int(sys.argv[4]))
