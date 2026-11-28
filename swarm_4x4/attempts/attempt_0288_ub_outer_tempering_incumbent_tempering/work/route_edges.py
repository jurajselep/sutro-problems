"""Join exact allocation with one- and two-edge substitutions on tied adjoints."""
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import sys
import time

from adjoint import WORK
from exact_alloc import (SSAOp, SSAProgram, canonicalize_ssa, emit_ir_from_ssa,
                         parse_ir_to_ssa, solve_tier_exact, verify_and_score_ir)
from splice import describe


def graph(program):
    return [tuple((parent,tuple(sorted(users))) for _,_,parent,users in rows)
            for rows in describe(program)[1]]


def alternatives(program):
    owner = {v:v for v in range(32)}
    versions = defaultdict(list,{v:[v] for v in range(32)})
    for i,op in enumerate(program.ops):
        for slot,v in enumerate(op.srcs):
            if v in owner:
                for other in versions[owner[v]]:
                    if other != v:
                        yield i,slot,other
        if op.code=="copy" and op.srcs[0] in owner:
            source = owner[op.srcs[0]]
            owner[op.dest] = source
            versions[source].append(op.dest)


def run(seconds, seeds):
    end = time.monotonic()+seconds
    reference,_ = parse_ir_to_ssa((WORK/"incumbent.ir").read_text())
    reference_graph = graph(reference)
    reference_code = [op.code for op in reference.ops if op.code!="copy"]
    best = 666
    checked = 0
    seen = set()
    programs = [parse_ir_to_ssa(path.read_text())[0] for path in seeds]
    changes = [list(alternatives(program)) for program in programs]
    for count in (1,2):
        for seed,program,edges in zip(seeds,programs,changes):
            for variant in combinations(edges,count):
                if time.monotonic() >= end:
                    print("done",best,checked,flush=True)
                    return
                ops = program.ops.copy()
                for order,slot,target in variant:
                    op = ops[order]
                    srcs = list(op.srcs)
                    srcs[slot] = target
                    ops[order] = SSAOp(op.code,op.dest,tuple(srcs))
                result = canonicalize_ssa(SSAProgram(ops,program.outputs))
                tag = tuple(result.ops)
                if tag in seen:
                    continue
                seen.add(tag)
                if ([op.code for op in result.ops if op.code!="copy"] == reference_code
                        or graph(result) == reference_graph):
                    continue
                assign, score, exact = solve_tier_exact(result,max_tier=7,time_limit=.18,cutoff=best-1)
                checked += 1
                if assign is not None:
                    ir = emit_ir_from_ssa(result,assign)
                    assert verify_and_score_ir(ir)==score<best
                    best = score
                    (WORK/"edges_best.ir").write_text(ir)
                    print("best",best,checked,seed,variant,exact,flush=True)
    print("done",best,checked,flush=True)


if __name__=="__main__":
    run(float(sys.argv[1]),tuple(map(Path,sys.argv[2:])))
