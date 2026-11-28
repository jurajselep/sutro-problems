"""Exact-color short capture/reduction shifts with the new relay retained."""
from pathlib import Path
import sys
import time

from adjoint import WORK
from exact_alloc import SSAProgram, canonicalize_ssa, emit_ir_from_ssa, parse_ir_to_ssa, solve_tier_exact
from matmul import score_4x4


def run(seconds,path):
    start = time.monotonic()
    original = parse_ir_to_ssa((WORK/"incumbent.ir").read_text())[0]
    opword = tuple(op.code for op in original.ops if op.code!="copy")
    best = score_4x4(path.read_text())
    program = parse_ir_to_ssa(path.read_text())[0]
    count = 0
    seen = set()
    while time.monotonic()-start < seconds:
        found = False
        positions = {op.dest:i for i,op in enumerate(program.ops)}
        last = {key:len(program.ops) for key in program.outputs}
        for index,op in reversed(list(enumerate(program.ops))):
            for v in op.srcs:
                last[v] = min(last.get(v,len(program.ops)),index)
        spans = [(i,op)
                 for i,op in enumerate(program.ops)]
        spans.sort(key=lambda pair:min(abs(pair[0]-seam) for seam in (18,50,84,105)))
        for i,op in spans:
            first = max((positions.get(source,-1)+1 for source in op.srcs))
            high = last[op.dest]-1
            for step in (-1,1,-2,2,-3,3,-4,4,-5,5,-6,6):
                if time.monotonic()-start >= seconds:
                    print("done",best,count,flush=True)
                    return
                j = i+step
                if not first<=j<=high:
                    continue
                ops = program.ops.copy()
                ops.insert(j,ops.pop(i))
                trial = canonicalize_ssa(SSAProgram(ops,program.outputs))
                if tuple(trial.ops) in seen or tuple(op.code for op in trial.ops if op.code!="copy")==opword:
                    continue
                seen.add(tuple(trial.ops))
                assign, score, exact = solve_tier_exact(trial,max_tier=7,time_limit=.25,cutoff=best-1)
                count += 1
                if assign is None:
                    continue
                ir = emit_ir_from_ssa(trial,assign)
                assert score_4x4(ir)==score<best
                best, program, found = score,trial,True
                (WORK/"retime_best.ir").write_text(ir)
                print("best",score,i,j,count,exact,flush=True)
                break
            if found:
                break
        if not found:
            break
    print("done",best,count,flush=True)


if __name__=="__main__":
    run(float(sys.argv[1]),Path(sys.argv[2]))
