"""Require one changed input copy graph while pricing the seam jointly."""
from collections import defaultdict
from pathlib import Path
import sys
import time

from seam_price import SeamTrace, optimize
from adjoint import WORK
from exact_alloc import parse_ir_to_ssa, verify_and_score_ir
from splice import describe


def signature(pattern):
    vertices = {op.dest:i+1 for i,(_,op) in enumerate(sorted(pattern.ops))}
    return (tuple(vertices.get(op.srcs[0],0) for _,op in sorted(pattern.ops)),
            tuple(vertices.get(v,0) for _,v in sorted(pattern.routes)))


class ChangedSeamTrace(SeamTrace):
    forced_owner = -1

    def input_patterns(self, owner, shift):
        base = signature(self.baseline[owner])
        for variant in super().input_patterns(owner,shift):
            if owner != self.forced_owner or signature(variant) != base:
                yield variant


def run(seconds, paths):
    end = time.monotonic()+seconds
    template,_ = parse_ir_to_ssa(paths[0].read_text())
    codes = tuple(op.code for op in template.ops if op.code!="copy")
    base_graph = describe(template)[1]
    def graph(rows):
        return tuple((parent,tuple(sorted(users))) for _,_,parent,users in rows)
    best = 670
    counts = defaultdict(int)
    for path in paths[1:]:
        trace = ChangedSeamTrace(path.read_text())
        for seam in (16,32,48):
            trace.seam_tick = trace.math[seam][0]
            affected = tuple(dict.fromkeys(
                trace.origins[src] for _,op in trace.math[seam-2:seam+2] for src in op.srcs))
            for owner in affected:
                if time.monotonic()>end:
                    print("done",best,dict(counts),flush=True)
                    return
                trace.forced_owner = owner
                nearby = [op for _,op in trace.math[seam-2:seam+2]]
                related = sorted(
                    {32+trace.owners[op.dest][1] for op in nearby
                     if owner in (trace.origins[s] for s in op.srcs)})
                others = {trace.origins[s] for op in nearby if owner in (trace.origins[r] for r in op.srcs)
                          for s in op.srcs}
                for changed in ({owner,*related},{*others,*related}):
                    status,lower,ir=optimize(trace,changed,best-1,1.8,True,prune=True)
                    counts[status]+=1
                    print(path.name,seam,owner,sorted(changed),status,lower,flush=True)
                    if ir is None:
                        continue
                    program,_=parse_ir_to_ssa(ir)
                    if tuple(op.code for op in program.ops if op.code!="copy")==codes:
                        counts["same arithmetic"]+=1
                        continue
                    fresh = [i for i,rows in enumerate(describe(program)[1]) if graph(rows)!=graph(base_graph[i])]
                    if fresh:
                        best = verify_and_score_ir(ir)
                        (WORK/"force_best.ir").write_text(ir)
                        print("best",best,fresh,flush=True)
    print("done",best,dict(counts),flush=True)


if __name__ == "__main__":
    run(float(sys.argv[1]),tuple(map(Path,sys.argv[2:])))
