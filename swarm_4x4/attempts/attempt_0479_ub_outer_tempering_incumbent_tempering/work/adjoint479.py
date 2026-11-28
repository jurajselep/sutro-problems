"""Reverse the B input leg, then schedule the resulting four-term reductions."""
from collections import defaultdict, Counter
from pathlib import Path
import argparse
import itertools
import random
import sys
import time

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parent.parent.glob("attempt_0097*/work"))))
from exact_alloc import (SSAOp, SSAProgram, canonicalize_ssa, decompile_semantics,
                         emit_ir_from_ssa, parse_ir_to_ssa, solve_tier_exact,
                         verify_and_score_ir)


def pullback(program):
    roots = {i: i for i in range(32)}
    for op in program.ops:
        if op.code == "copy":
            roots[op.dest] = roots[op.srcs[0]]
    cotangent = dict(zip(program.outputs, range(16)))
    terms = {}
    for op in reversed(program.ops):
        if op.dest not in cotangent:
            continue
        y = cotangent.pop(op.dest)
        if op.code != "mul":
            assert op.code in ("add", "copy")
            for u in op.srcs:
                assert u not in cotangent
                cotangent[u] = y
            continue
        a, b = sorted(roots[u] for u in op.srcs)
        k, j = divmod(b - 16, 4)
        i = a // 4
        assert a % 4 == k and y == 4*i + j
        # Pull back dB[k,j] += A[i,k] * Y[i,j], with A^T the first IR input.
        terms[k, i, j] = (4*k+i, 16+y, 4*k+j)
    assert len(terms) == 64 and not cotangent
    return terms, roots


def reverse_schedule(terms):
    ops = []
    sums = [None] * 16
    counts = Counter(u for a,b,_ in terms.values() for u in (a,b))
    captures = {}

    def emit(code, *srcs):
        dest = 32 + len(ops)
        ops.append(SSAOp(code, dest, srcs))
        return dest

    # Capture the last three reads when they are first needed.
    for a,b,c in terms.values():
        for u in (a,b):
            if counts[u] == 3:
                captures[u] = emit("copy", u)
            counts[u] -= 1
        p = emit("mul", captures.get(a,a), captures.get(b,b))
        sums[c] = p if sums[c] is None else emit("add", sums[c], p)
    return SSAProgram(ops, tuple(sums))


def packet_schedule(control, terms, roots):
    ops = []
    # Use normalized packet coordinates to schedule the adjoint leaves.
    for op in control.ops:
        if op.code == "mul":
            a,b = sorted(roots[u] for u in op.srcs)
            row, inner = divmod(a,4)
            col = (b-16)%4
            left,right,out = terms[row,inner,col]
            assert out == 4*row+col
            assert {roots[u] for u in op.srcs} == {left, right}
            op = SSAOp("mul",op.dest,op.srcs)
        ops.append(op)
    return SSAProgram(ops, control.outputs)


def change_routes(program, roots, selected, plan):
    # Original copies for the selected owners are removed before regeneration.
    ops = [op for op in program.ops if op.code != "copy" or roots[op.dest] not in selected]
    bindings = {}
    inserts = defaultdict(list)
    for index, (source, at, readers) in enumerate(plan):
        dest = 300 + index
        inserts[at].append(SSAOp("copy", dest, (source,)))
        for edge in readers:
            bindings[edge] = dest
    result = []
    for op in ops:
        result.extend(inserts[op.dest])
        srcs = tuple(bindings.get((op.dest,i), roots[u] if roots.get(u) in selected else u)
                     for i,u in enumerate(op.srcs))
        result.append(SSAOp(op.code,op.dest,srcs))
    return canonicalize_ssa(SSAProgram(result,program.outputs))


def changes(program):
    positions = {op.dest:i for i,op in enumerate(program.ops)}
    users = defaultdict(list)
    for i,op in enumerate(program.ops):
        for u in op.srcs:
            users[u].append(i)
    for i,op in enumerate(program.ops):
        if op.code != "add":
            continue
        start = max(positions[u] for u in op.srcs)+1
        end = min(users[op.dest],default=len(program.ops))
        for j in range(max(start,i-9),min(end,i+9)+1):
            if j in (i,i+1) or not any(x.code=="mul" for x in program.ops[min(i,j):max(i,j)]):
                continue
            ops = program.ops[:i]+program.ops[i+1:]
            at = j-(j>i)
            yield (op.dest,j), SSAProgram(ops[:at]+[op]+ops[at:],program.outputs)


def readers(program, roots, owner):
    return tuple((op.dest,i) for op in program.ops if op.code=="mul"
                 for i,u in enumerate(op.srcs) if roots[u]==owner)


def plans(program, uses, owner):
    pos = {op.dest:i for i,op in enumerate(program.ops)}
    for size in (1,2,3,4):
        for edges in itertools.combinations(uses,size):
            first = pos[edges[0][0]]
            for at in range(max(0,first-6),first+1):
                if program.ops[at].code == "copy":
                    continue
                anchor = program.ops[at].dest
                yield [(owner,anchor,edges)]
                if size >= 2:
                    # First capture supplies an initial subpacket and chains the rest.
                    for split in range(1,size):
                        yield [(owner,anchor,edges[:split]),
                               (300,edges[split][0],edges[split:])]


def check(program, destination, cap=None):
    program = canonicalize_ssa(program)
    decompile_semantics(program)
    assignment,score,exact = solve_tier_exact(program,cutoff=cap,time_limit=.35)
    if assignment is not None:
        text = emit_ir_from_ssa(program,assignment)
        assert verify_and_score_ir(text) == score
        destination.write_text(text)
        print("score",score,"optimal",exact,flush=True)
        return score


def main():
    options = argparse.ArgumentParser()
    options.add_argument("mode",choices=("probe","seam"))
    options.add_argument("seconds",type=float,nargs="?",default=100)
    args = options.parse_args()
    control,_ = parse_ir_to_ssa((WORK/"control.ir").read_text())
    terms,roots = pullback(control)
    if args.mode == "probe":
        check(reverse_schedule(terms),WORK/"probe.ir")
        return
    scaffold = packet_schedule(control,terms,roots)
    # Keep existing placements as boundary conditions; the two late adjacent
    # B-side packets are reassigned from their arithmetic readers.
    residents = dict(enumerate(range(32)))
    for old in control.ops:
        if old.code=="copy":
            residents[old.dest] = roots[old.dest]
    owners = (30,29)
    rng = random.Random(479)
    moves = list(changes(scaffold))
    moves.sort(key=lambda pair: min(abs(pair[0][0]-r[0])
         for u in owners for r in readers(scaffold,residents,u)))
    trials = []
    for key,pg in moves:
        us = [readers(pg,residents,u) for u in owners]
        options = [list(plans(pg,us[i],u)) for i,u in enumerate(owners)]
        for seed in range(45):
            pair = []
            for i, u in enumerate(owners):
                choices = options[i]
                if seed == 0:
                    pair.append([(u,us[i][0][0],us[i])])
                else:
                    pair.append(rng.choice(choices))
            # Disambiguate the parent of the second packet's chained replica.
            second = [(300+len(pair[0]) if p==300 else p,t,edges)
                      for p,t,edges in pair[1]]
            trials.append((key,pg,pair[0]+second))
    first = trials[:45]
    rest = trials[45:]
    rng.shuffle(rest)
    best = 900
    end = time.monotonic()+args.seconds
    rounds = 0
    seen = set()
    for key,pg,plan in first+rest:
        if time.monotonic() >= end:
            break
        cand = change_routes(pg,residents,owners,plan)
        word = tuple(o.code for o in cand.ops if o.code!="copy")
        assert word != tuple(o.code for o in control.ops if o.code!="copy")
        if tuple(cand.ops) in seen:
            continue
        seen.add(tuple(cand.ops))
        rounds += 1
        score = check(cand,WORK/"seam.ir",best)
        if score is not None:
            best = score
            print("witness",rounds,key,plan,flush=True)
    print("done",rounds,best,flush=True)


if __name__ == "__main__":
    main()
