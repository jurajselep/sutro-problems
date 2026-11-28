"""Exact-color local packet and fresh-route perturbations of the adjoint."""
from itertools import product
from pathlib import Path
import random
import sys
import time

from adjoint import WORK, pullback
from exact_alloc import parse_ir_to_ssa, solve_tier_exact, emit_ir_from_ssa
from splice import build, describe
from matmul import score_4x4


def stencil(rhs):
    rng = random.Random(288)
    options = [(), *(((mask,lead,False),) for mask in (3,6,7,12,14,15) for lead in (0,1,2)),
               ((3,0,False),(12,0,True)), ((3,0,False),(12,0,False))]
    for seam in (16,32,48):
        for out, shift in product(range(16),(-1,1,-2,2)):
            for preferred,_,mask,_ in rhs[0][2][out]:
                if abs(preferred-seam) <= 5:
                    yield (0,)*4, (0,)*16, {("sum",out,mask):shift}, None, {}
        for out, capture_owner, route in product(range(16),range(32),options):
            inner = capture_owner%4 if capture_owner<16 else (capture_owner-16)//4
            if inner not in (seam//16-1,seam//16):
                continue
            if (out//4 if capture_owner<16 else out%4) != (capture_owner//4 if capture_owner<16 else capture_owner%4):
                continue
            points = [(abs(rank-seam), mask) for rank,_,mask,_ in rhs[0][2][out]]
            _, mask = min(points)
            for delay in (-1,1):
                yield (0,)*4, (0,)*16, {("sum",out,mask):delay}, None, {capture_owner:route}
    while True:
        seam = rng.choice((16,32,48))
        pan = [0]*4
        if rng.randrange(3)==0:
            pan[rng.choice((seam//16-1,seam//16))]=1
        selected = [0]*16
        if rng.randrange(5)==0:
            selected[rng.randrange(16)]=1
        owners = [i for i in range(32) if (i%4 if i<16 else (i-16)//4) in (seam//16-1,seam//16)]
        routes = {i:rng.choice(options) for i in rng.sample(owners,rng.choice((1,1,2)))}
        out = rng.randrange(16)
        _, _, mask, _ = min(rhs[selected[out]][2][out], key=lambda row: abs(row[0]-seam))
        shift = {("sum",out,mask):rng.randrange(-3,4)}
        swap = rng.choice((None,None,None,(seam-1,seam),(seam-2,seam),(seam-1,seam+1)))
        yield tuple(pan),tuple(selected),shift,swap,routes


def search(seconds, template_path, alt_path):
    end = time.monotonic()+seconds
    template,alt = (parse_ir_to_ssa(path.read_text())[0] for path in (template_path,alt_path))
    words = tuple(op.code for op in template.ops if op.code!="copy")
    descriptions = describe(template),describe(alt)
    leaves = {(a%4,c):(a,b,c) for a,b,c in pullback(template)}
    tagged = set()
    best, scored, exacts = 10000,0,0
    for panel, red, delay, swap, routes in stencil(descriptions):
        if time.monotonic() > end:
            break
        trace = build(leaves,descriptions,panel,red,delay,swap,routes)
        if tuple(op.code for op in trace.ops if op.code!="copy") == words:
            continue
        tag = tuple(trace.ops)
        if tag in tagged:
            continue
        tagged.add(tag)
        assign, score, exact = solve_tier_exact(trace,max_tier=7,time_limit=.25,
                                                cutoff=best if best<10000 else None)
        scored += 1
        exacts += bool(exact)
        if assign is not None and score < best:
            ir = emit_ir_from_ssa(trace,assign)
            assert score_4x4(ir)==score
            best = score
            (WORK/"frontier_best.tmp").write_text(ir)
            (WORK/"frontier_best.tmp").replace(WORK/"frontier_best.ir")
            print("best",best,scored,exact,panel,red,delay,swap,routes,flush=True)
    print("done",best,scored,exacts,flush=True)


if __name__ == "__main__":
    search(float(sys.argv[1]),Path(sys.argv[2]),Path(sys.argv[3]))
