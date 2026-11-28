from pathlib import Path
import sys
W=Path(__file__).resolve().parent
A=W.parent.parent
sys.path.insert(0,str(next(A.glob('attempt_0009*/work'))))
import exact_alloc as ea
import numpy as np
control=W.parent/'candidate/best_4x4.ir'
twin=next(A.glob('attempt_0069*/work/best_changed_fork.ir'))
def inspect(path):
    p,a=ea.parse_ir_to_ssa(path.read_text())
    tags=ea.decompile_semantics(p)
    for i,o in enumerate(p.ops):
        if tags[o.dest] in [('A',1,3),('A',2,3),('B',3,0)] or any(tags[v] in [('A',1,3),('A',2,3),('B',3,0)] for v in o.srcs):
            print(i,o,'address',a[o.dest], 'tags',tags[o.dest], [tags[x] for x in o.srcs])
    return p
if __name__=='__main__':
    for path in (control,twin):
        p=inspect(path)
        sol,cost,opt=ea.solve_tier_exact(p,max_tier=8,time_limit=4)
        print(path.name, cost,opt, bool(sol))
        assert ea.verify_and_score_ir(ea.emit_ir_from_ssa(p,sol))==cost
