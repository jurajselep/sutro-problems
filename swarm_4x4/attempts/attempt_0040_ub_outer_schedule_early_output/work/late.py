"""Examine jointly reordered final-column additions and finalization frontiers."""
from itertools import permutations, product
from early import W, ea, run

def variants():
    p=ea.parse_ir_to_ssa((W/'combined_667_9-0-0.ir').read_text())[0]
    start=127
    sem=ea.decompile_semantics(p)
    original={0:(2,0,0,0),4:(5,0,0,0)}
    for c in (0,4,8,12):
        for tree in range(15):
            for a,b in ((0,0),(0,2),(2,0),(0,4),(0,6),(4,0),(8,0),(0,8),(2,4)):
                for tail_rank in ((4,12,8,0),(4,8,12,0),(4,12,0,8),(12,8,4,0),(8,4,12,0)):
                    ranked={item:j for j,item in enumerate(tail_rank)}
                    leaves=[op for op in p.ops[start:] if op.code=='mul']
                    existing=set(o.dest for o in leaves)
                    leaves.sort(key=lambda op:ranked[sem[op.dest][1]])
                    rest=[o for o in p.ops[start:] if o.dest not in existing]
                    ordered=ea.SSAProgram(p.ops[:start]+leaves+rest,p.outputs)
                    if not ea.verify_classical_ssa(ordered):
                        continue
                    opts={c:(tree,a,b,0)}
                    q=ea.rebuild_reduction_trees(ordered,opts)
                    yield dict(c=c,tree=tree,a=a,b=b,tail=tail_rank),q,667
if __name__=='__main__':
    run(variants(),'late',1)
