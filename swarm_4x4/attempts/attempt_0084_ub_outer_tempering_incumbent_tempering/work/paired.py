from search import *
from bundle import active_set,relocate

def run(source,seconds,seed):
    rng=random.Random(seed)
    prog,_=parse_ir_to_ssa(Path(source).read_text())
    active=active_set(prog)
    ir,best,exact=measure(prog,limit=5)
    out=Path(f'work/paired_{seed}.ir')
    out.write_text(ir)
    print('seed',best,exact,flush=True)
    start=time.monotonic()
    tested=0
    seen=set()
    while time.monotonic()-start<seconds:
        first=relocate(prog.ops,active,rng)
        if first is None:
            continue
        second=relocate(first,active,rng)
        if second is None or second==prog.ops:
            continue
        q=canonicalize_ssa(SSAProgram(second,prog.outputs))
        key=tuple(q.ops),q.outputs
        if key in seen:
            continue
        seen.add(key)
        tested+=1
        ir,score,exact=measure(q,cutoff=best,limit=.35)
        if ir and score<best:
            prog,best=q,score
            active=active_set(prog)
            out.write_text(ir)
            print('best',best,exact,breakdown(ir),flush=True)
    print('done',best,tested,flush=True)

if __name__=='__main__':
    run(sys.argv[1],float(sys.argv[2]),int(sys.argv[3]))
