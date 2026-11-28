from collections import defaultdict
from pathlib import Path
import itertools
import random
import sys
import time

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parent.parent.glob("attempt_0097*/work"))))
from exact_alloc import SSAOp, SSAProgram, parse_ir_to_ssa, solve_tier_exact, emit_ir_from_ssa

def adjoint(program):
    """Pull an output pairing through the adds, then differentiate in A."""
    origins = {i: i for i in range(32)}
    for op in program.ops:
        if op.code == "copy" and op.srcs[0] in origins:
            origins[op.dest] = origins[op.srcs[0]]
    feedback = defaultdict(list)
    for out, value in enumerate(program.outputs):
        feedback[value].append(out)
    terms = {}
    for op in reversed(program.ops):
        for y in feedback.pop(op.dest, []):
            if op.code != "mul":
                assert op.code in ("copy", "add")
                for operand in op.srcs:
                    feedback[operand].append(y)
                continue
            a,b = sorted(origins[s] for s in op.srcs)
            i,k = divmod(a,4)
            row,j = divmod(y,4)
            assert row == i and b == 16+4*k+j
            terms[i,j,k] = (y,16+4*j+k,a)
    assert not feedback and len(terms) == 64
    return terms

def order_wave(terms, rowpack, innerpack, colpack, axes, snake):
    widths = (rowpack,innerpack,colpack)
    ordered = []
    for outer in itertools.product(*(range(0,4,widths[a]) for a in axes)):
        start = dict(zip(axes,outer))
        inner_axes = axes if not snake or sum(outer) % 4 == 0 else tuple(reversed(axes))
        for coords in itertools.product(*(range(start[a],start[a]+widths[a]) for a in inner_axes)):
            x = dict(zip(inner_axes,coords))
            ordered.append(terms[x[0],x[1],x[2]])
    return ordered

def lower(terms, gaps, singletons, stagger, mode, balance, relay):
    uses = defaultdict(list)
    for slot,(a,b,_) in enumerate(terms):
        uses[a].append(slot)
        uses[b].append(slot)
    captures = defaultdict(list)
    for owner, slots in uses.items():
        groups = []
        for slot in slots:
            if not groups or slot-groups[-1][-1] > gaps[owner//16]:
                groups.append([])
            groups[-1].append(slot)
        for group in groups:
            if len(group) >= 2 or (singletons and group[0] >= singletons):
                captures[max(0,group[0]-stagger)].append((owner,group))
    ops = []
    mapped = {}
    prev = {}
    pending = [[] for _ in range(16)]
    delays = defaultdict(list)
    seen = [0]*16

    def emit(code,*srcs):
        dest = len(ops)+32
        ops.append(SSAOp(code,dest,srcs))
        return dest

    def reduce(out,left,right):
        values = pending[out]
        if right < len(values):
            value = emit("add",values[left],values[right])
            values.pop(right)
            values[left] = value

    for slot,(a,b,out) in enumerate(terms):
        for owner,group in captures[slot]:
            parent = prev.get(owner,owner) if relay else owner
            replica = emit("copy",parent)
            prev[owner] = replica
            for reader in group:
                mapped[owner,reader] = replica
        pending[out].append(emit("mul",mapped.get((a,slot),a),mapped.get((b,slot),b)))
        seen[out] += 1
        if seen[out] == 2 or (seen[out] == 3 and not (balance >> out & 1)):
            delays[slot+mode].append((out,0,1))
        if seen[out] == 4:
            delays[slot+mode].append((out,0,1))
        for out,left,right in delays.pop(slot,()):
            if len(pending[out])==3 and (balance >> out & 1):
                reduce(out,1,2)
            reduce(out,left,right)
    for slot in sorted(delays):
        for out,_,_ in delays[slot]:
            if len(pending[out])==3 and (balance >> out & 1):
                reduce(out,1,2)
            reduce(out,0,1)
    for out in range(16):
        while len(pending[out])>1:
            reduce(out,0,1)
    return SSAProgram(ops,tuple(v[0] for v in pending))

def main(seconds):
    deadline = time.monotonic()+seconds
    original,_ = parse_ir_to_ssa((WORK/"incumbent.ir").read_text())
    old_word = [o.code for o in original.ops if o.code != "copy"]
    terms = adjoint(original)
    rng = random.Random(353)
    probe = iter(itertools.product(((2,2,2),(1,1,1),(2,1,2),(4,1,4),(4,2,2),(2,2,4)),
                ((1,0,2),(1,2,0),(0,2,1),(2,0,1),(0,1,2),(2,1,0)),
                (True,False), ((3,3),(2,5),(5,2)), (0,), (0,), (0,1), (0,0x6996), (False,True)))
    best = 10000
    trials = 0
    while time.monotonic()<deadline:
        state = next(probe,None)
        if state is None:
            state = (tuple(rng.choice((1,2,4)) for _ in range(3)),
                     tuple(rng.sample(range(3),3)),rng.choice((False,True)),
                     (rng.randrange(1,10),rng.randrange(1,10)),rng.choice((0,16,32,48)),
                     rng.randrange(3),rng.randrange(4),rng.getrandbits(16),bool(rng.randrange(2)))
        widths, axes, snake, *route = state
        program = lower(order_wave(terms,*widths,axes,snake),*route)
        if old_word == [o.code for o in program.ops if o.code != "copy"]:
            continue
        assignment, score, optimal = solve_tier_exact(program,max_tier=7,time_limit=.5,
                                                   cutoff=None if best==10000 else best-1)
        trials += 1
        if assignment and score < best:
            best = score
            tmp = WORK/"wave.tmp"
            tmp.write_text(emit_ir_from_ssa(program,assignment))
            tmp.replace(WORK/"wave.ir")
            print(trials,score,optimal,state,flush=True)
    print("done",trials,best,flush=True)

if __name__ == "__main__":
    main(float(sys.argv[1]))
