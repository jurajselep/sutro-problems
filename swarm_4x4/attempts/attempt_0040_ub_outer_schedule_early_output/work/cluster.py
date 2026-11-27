"""Advance clusters of output tails to shorten shared and competing live ranges."""
import argparse
from itertools import combinations
from early import BASE,W,ea,run

def cluster_pulls(pg, cutoff, before):
    pos={o.dest:i for i,o in enumerate(pg.ops)}
    finish=[pos[v] for v in pg.outputs]
    sem=ea.decompile_semantics(pg)
    seen=set()
    for size in (2,3,4):
        for group in combinations(range(16),size):
            rows={c//4 for c in group}
            cols={c%4 for c in group}
            if len(rows)>1 and len(cols)>1:
                continue
            finish_max=max(finish[c] for c in group)
            finish_min=min(finish[c] for c in group)
            output_order=sorted(group,key=lambda c:finish[c])
            for insert in range(max(before,finish_min-45),finish_max):
                for mode in ('stable','grouped'):
                    used=set()
                    moved=[]
                    def pull(v):
                        i=pos.get(v,-1)
                        if i<insert or i in used:
                            return
                        for s in pg.ops[i].srcs:
                            pull(s)
                        used.add(i)
                        moved.append(i)
                    for c in output_order:
                        pull(pg.outputs[c])
                    if mode=='stable':
                        moved.sort()
                    if len(moved)>20:
                        continue
                    schedule=tuple(range(insert))+tuple(moved)+tuple(i for i in range(insert,len(pg.ops)) if i not in used)
                    if schedule in seen:
                        continue
                    seen.add(schedule)
                    if not any(schedule.index(finish[c])<finish[c] for c in group):
                        continue
                    yield dict(group=group,insert=insert+1,mode=mode),ea.SSAProgram([pg.ops[i] for i in schedule],pg.outputs),cutoff

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--seed',default='cross_668.ir')
    p.add_argument('--cutoff',default=669,type=int)
    p.add_argument('--workers',default=1,type=int)
    p.add_argument('--before',default=57,type=int)
    p.add_argument('--label',default='cluster')
    a=p.parse_args()
    pg=ea.parse_ir_to_ssa((W/a.seed).read_text())[0] if a.seed else BASE
    run(cluster_pulls(pg,a.cutoff,a.before),a.label,a.workers)
