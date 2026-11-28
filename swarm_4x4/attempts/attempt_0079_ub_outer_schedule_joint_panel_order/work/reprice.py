"""Check near-incumbent dual ranks omitted by the low-bound shortlist."""
from collections import Counter, defaultdict
from pathlib import Path
import random
import sys
from dual import ea

W=Path(__file__).resolve().parent
def run():
    pg,_=ea.parse_ir_to_ssa((W/'frozen.ir').read_text())
    buckets=defaultdict(list)
    rng=random.Random(79009)
    serials=set()
    seen=Counter()
    for filename,has_out in [('stages110.pool',False),('packets220.pool',True)]:
        with (W/filename).open() as f:
            for line in f:
                prefix=line.split(maxsplit=2)
                mode,rank=map(int,prefix[:2])
                if not 660*256<=rank<=665*256:
                    continue
                seen[filename]+=1
                key=filename,mode,rank//128
                group=buckets[key]
                item=rng.random(),rank,prefix[2],has_out
                if len(group)<9:group.append(item)
                elif item<max(group):
                    group.remove(max(group))
                    group.append(item)
    plan=[]
    for bucket in buckets.values():
        plan.extend(bucket)
    plan.sort()
    print('SCREENED',dict(seen),'shortlisted',len(plan),flush=True)
    best=1000
    counts=Counter()
    for _,rank,encoded,has_out in plan:
        vals=list(map(int,encoded.split()))
        if has_out:
            output=tuple(vals[-16:])
            vals=vals[:-16]
        else:
            output=pg.outputs
        ops=[ea.SSAOp(pg.ops[i].code if i<len(pg.ops) else 'copy',i+32,(a,b) if b>=0 else (a,))
             for i,a,b in zip(vals[::3],vals[1::3],vals[2::3])]
        q=ea.canonicalize_ssa(ea.SSAProgram(ops,output))
        s=tuple(tuple(sorted(o.srcs)) for o in q.ops),q.outputs
        if s in serials:continue
        serials.add(s)
        a,c,e=ea.solve_tier_exact(q,max_tier=8,cutoff=666,time_limit=.4)
        counts[c]+=1
        if a and c<best:
            ir=ea.emit_ir_from_ssa(q,a)
            assert ea.verify_and_score_ir(ir)==c
            (W/'repriced.ir').write_text(ir)
            best=c
            print('BEST',c,'exact',e,'rank',rank/256,'checked',len(serials),flush=True)
            if c<665:break
        if len(serials)%100==0:print('PROGRESS',len(serials),min(counts),flush=True)
    print('FINAL',len(serials),best,dict(counts),flush=True)
if __name__=='__main__':run()
