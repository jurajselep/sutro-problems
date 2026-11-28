"""Co-stage tile intermediates consumed by more than one local operation."""
from tile import *
from search import parse_ir_to_ssa, addr_cost
from collections import Counter, defaultdict
import time

def choices(prog,tile_idx):
    affected={prog.outputs[sem[r][1]] for r in tiles[tile_idx][3]}
    readers=defaultdict(list)
    birth={op.dest:i for i,op in enumerate(prog.ops)}
    for i,op in enumerate(prog.ops):
        for src in op.srcs:
            readers[src].append(i)
    for op in reversed(prog.ops):
        if op.dest in affected:
            affected.update(op.srcs)
    opts={}
    for v in sorted(affected & birth.keys()):
        reads=readers[v]
        if len(reads)<2:
            continue
        for length in range(2,len(reads)+1):
            for subset in it.combinations(reads,length):
                if subset[-1]-subset[0]>36:
                    continue
                cuts=range(max(birth[v]+1,subset[0]-7),subset[0]+1)
                opts.setdefault(v,[]).extend((v,subset,cut) for cut in cuts)
    return opts

def schedule_copies(prog, plans):
    n=max(o.dest for o in prog.ops)+1
    reads={}
    inserts=defaultdict(list)
    for k,(v,steps,cut) in enumerate(plans):
        for step in steps:
            reads[step,v]=n+k
        inserts[cut].append(SSAOp('copy',n+k,(v,)))
    ops=[]
    for i,op in enumerate(prog.ops):
        ops.extend(inserts.get(i,[]))
        ops.append(SSAOp(op.code,op.dest,tuple(reads.get((i,s),s) for s in op.srcs)))
    return canonicalize_ssa(SSAProgram(ops,prog.outputs))

def run(tile_idx,path,seed,seconds):
    start=time.monotonic()
    rng=random.Random(seed)
    prog,_=parse_ir_to_ssa(Path(path).read_text())
    orig=best=verify_and_score_ir(Path(path).read_text())
    count=Counter()
    groups=choices(prog,tile_idx)
    families=[(group,) for group in groups.values()]
    families.extend(it.combinations(groups.values(),2))
    trials=[plans for family in families for plans in it.product(*family)]
    rng.shuffle(trials)
    print('trials',len(trials),'intermediates',len(groups),flush=True)
    for plans in trials:
        if time.monotonic()-start>=seconds:
            break
        trial=schedule_copies(prog,plans)
        count[len(plans)]+=1
        ir,cost,exact=measure(trial,cutoff=best,limit=.4)
        if ir and cost<best:
            best=cost
            Path(f'work/shared{seed}.ir').write_text(ir)
            print('best',best,exact,plans,dict(count),flush=True)
    print('done',orig,best,dict(count),flush=True)

if __name__=='__main__':
    run(int(sys.argv[1]),sys.argv[2],int(sys.argv[3]),float(sys.argv[4]))
