"""Route tile inputs by jointly replacing all their incumbent copies."""
from tile import *
from search import parse_ir_to_ssa
from collections import Counter
import time

def variants(prog, v, rng, two=False):
    aliases={v}
    for op in prog.ops:
        if op.code=='copy' and op.srcs[0] in aliases:
            aliases.add(op.dest)
    core=[o for o in prog.ops if o.dest not in aliases]
    reads=[(i,j) for i,o in enumerate(core) for j,s in enumerate(o.srcs) if s in aliases]
    assert len(reads)<=10
    fresh=max(o.dest for o in prog.ops)+1
    options=[0,*range(1<<(len(reads)))]
    rng.shuffle(options)
    for mask in options:
        partitions=[mask,((1<<len(reads))-1)^mask]
        cuts=[]
        for a in partitions:
            cuts.append(next((i for n,(i,_) in enumerate(reads) if a & (1<<n)), len(core)))
        earliest=(cuts[0],cuts[0]-1,cuts[0]-3,cuts[0]-8) if mask else (len(core),)
        if two and all(cuts[i]<len(core) for i in (0,1)):
            earliest=(cuts[0], cuts[0]-3)
        for cut in earliest:
            if cut<0:
                continue
            insert={cut:[SSAOp('copy',fresh,(v,))]} if mask else {}
            if two and cuts[1] <len(core):
                insert.setdefault(cuts[1],[]).append(SSAOp('copy',fresh+1,(v,)))
            op_list=core.copy()
            for n,(i,j) in enumerate(reads):
                o=op_list[i]
                source=fresh if mask & (1<<n) else (fresh+1 if two else v)
                op_list[i]=SSAOp(o.code,o.dest,tuple(source if t==j else s for t,s in enumerate(o.srcs)))
            for i,added in sorted(insert.items(),reverse=True):
                op_list[i:i]=added
            yield SSAProgram(op_list,prog.outputs)

def run(idx,path,seed,seconds,two):
    start=time.monotonic()
    prog,_=parse_ir_to_ssa(Path(path).read_text())
    orig=best=verify_and_score_ir(Path(path).read_text())
    rows,inner,cols,_=tiles[idx]
    coords=[4*i+k for i,k in it.product(rows,inner)] + [16+4*k+j for k,j in it.product(inner,cols)]
    rng=random.Random(seed)
    rng.shuffle(coords)
    counts=Counter()
    seen=set()
    for _ in range(3):
        for v in coords:
            for trial in variants(prog,v,rng,two):
                if time.monotonic()-start>=seconds:
                    print('done',orig,best,dict(counts),flush=True)
                    return
                canonical=canonicalize_ssa(trial)
                key=tuple(canonical.ops),canonical.outputs
                if key in seen:
                    continue
                seen.add(key)
                counts['tested']+=1
                ir,cost,exact=measure(canonical,cutoff=best,limit=.45)
                if ir and cost<best:
                    best,prog=cost,canonical
                    counts['improved']+=1
                    Path(f'work/restage{seed}.ir').write_text(ir)
                    print('best',best,exact,v,dict(counts),flush=True)
    print('done',orig,best,dict(counts),flush=True)

if __name__=='__main__':
    run(int(sys.argv[1]),sys.argv[2],int(sys.argv[3]),float(sys.argv[4]),bool(int(sys.argv[5])))
