"""Use incumbent packet geometry as a priority for freshly adjointed leaves."""
from collections import defaultdict
from itertools import product
import random
import sys
import time

from adjoint import WORK, pullback
from exact_alloc import (
    SSAOp, SSAProgram, decompile_semantics, emit_ir_from_ssa, parse_ir_to_ssa,
    solve_tier_exact, verify_classical_ssa,
)


def priority(original, leaves):
    tags = decompile_semantics(original)
    adjointed = {(a//4, a%4, out%4): (a,b,out) for a,b,out in leaves}
    ordered = []
    for op in original.ops:
        if op.code == "mul":
            _, out, mask = tags[op.dest]
            ordered.append(adjointed[out//4, mask.bit_length()-1, out%4])
    return ordered


def build(terms, lower_gap, upper_gap, open_count, trim, delays, stagger):
    uses = defaultdict(list)
    for step, (a,b,_) in enumerate(terms):
        uses[a].append(step)
        uses[b].append(step)
    schedule = defaultdict(list)
    for src, reads in uses.items():
        groups = []
        gap = lower_gap if src < 16 else upper_gap
        for read in reads:
            if not groups or read-groups[-1][-1] > gap:
                groups.append([])
            groups[-1].append(read)
        for group in groups:
            if group[0] < open_count and len(groups)==1:
                continue
            if len(group) > 1 or (len(group)==1 and trim and group[0]>=trim):
                schedule[max(0, group[0]-(stagger if len(group)>2 else 0))].append((src,group))
    ops = []
    captures = {}
    pending = [[] for _ in range(16)]
    output = [-1]*16
    def emit(code, *sources):
        dest = 32+len(ops)
        ops.append(SSAOp(code,dest,sources))
        return dest
    reductions = defaultdict(list)
    seen = [0]*16
    def reduce(out):
        values = pending[out]
        if len(values)>=2:
            values[:2] = [emit("add", *values[:2])]
    for slot,(a,b,out) in enumerate(terms):
        for owner,group in schedule[slot]:
            value = emit("copy", owner)
            for reader in group:
                captures[owner,reader] = value
        pending[out].append(emit("mul", captures.get((a,slot),a), captures.get((b,slot),b)))
        seen[out] += 1
        if seen[out] >= 2:
            delay = delays[(seen[out]-2)]
            reductions[slot+delay].append(out)
        for cell in reductions.pop(slot, ()):
            reduce(cell)
    for slot in sorted(reductions):
        for cell in reductions[slot]:
            reduce(cell)
    for out in range(16):
        assert len(pending[out])==1
        output[out] = pending[out][0]
    return SSAProgram(ops,tuple(output))


def run(budget):
    rng = random.Random(288)
    deadline = time.monotonic()+budget
    original,_ = parse_ir_to_ssa((WORK/"incumbent.ir").read_text())
    template = priority(original,pullback(original))
    old_word = [op.code for op in original.ops if op.code!="copy"]
    prelim = iter(product((None, (15,16), (31,32), (47,48), (14,16), (30,32), (46,48)),
                          (4,6,8),(3,4,6),(1,4,8),(0,),((0,0,0),(1,0,1)),(0,)))
    best = 10000
    count = 0
    frontier = []
    while time.monotonic() < deadline:
        state = next(prelim,None)
        if state is None:
            anchor = list(rng.choice(frontier)[1])
            choice = rng.randrange(len(anchor))
            anchor[choice] = (
                lambda: rng.choice(((15,16),(31,32),(47,48),(14,16),(30,32),(46,48),None)),
                lambda: rng.randrange(1,11), lambda: rng.randrange(1,11),
                lambda: rng.randrange(16), lambda: rng.choice((0,16,32,48,56)),
                lambda: tuple(rng.randrange(4) for _ in range(3)),
                lambda: rng.randrange(3),
            )[choice]()
            state = tuple(anchor)
        swap, *params = state
        terms = template.copy()
        if swap:
            a,b = swap
            terms[a:b+1] = terms[b:b+1]+terms[a:b]
        prog = build(terms,*params)
        if old_word == [op.code for op in prog.ops if op.code!="copy"]:
            continue
        assert verify_classical_ssa(prog)
        assign,score,exact = solve_tier_exact(prog,max_tier=7,time_limit=.35,cutoff=None if best==10000 else best+8)
        count += 1
        if assign is None:
            continue
        frontier.append((score,state))
        frontier.sort(key=lambda entry: entry[0])
        del frontier[30:]
        if score < best:
            best = score
            ir = emit_ir_from_ssa(prog,assign)
            (WORK/"template_best.tmp").write_text(ir)
            (WORK/"template_best.tmp").replace(WORK/"template_best.ir")
            print("best",count,best,exact,state,flush=True)
    print("done",count,best,flush=True)


if __name__=="__main__":
    run(float(sys.argv[1]))
