"""Exact coloring for paired late reductions and relay variants."""
from collections import defaultdict
import itertools
import random
import sys
import time
from pathlib import Path

from adjoint479 import check, canonicalize_ssa, parse_ir_to_ssa, SSAOp, SSAProgram, WORK
from audit import signature


def moves(pg, span, include_copy=True):
    users = defaultdict(list)
    defs = {o.dest: i for i,o in enumerate(pg.ops)}
    for i,o in enumerate(pg.ops):
        for u in o.srcs:
            users[u].append(i)
    for i,o in enumerate(pg.ops):
        if o.code == 'copy' and not include_copy:
            continue
        left = max((defs.get(u,-1) for u in o.srcs),default=-1)+1
        right = min(users[o.dest],default=len(pg.ops))
        for cut in range(max(left,i-span),min(right,i+span)+1):
            if cut in (i,i+1):
                continue
            at = cut-(cut>i)
            rest = pg.ops[:i]+pg.ops[i+1:]
            yield (i,cut,o.code), SSAProgram(rest[:at]+[o]+rest[at:],pg.outputs)


def rotations(pg):
    defs = {o.dest:i for i,o in enumerate(pg.ops)}
    for j,outer in enumerate(pg.ops):
        if outer.code != 'add':
            continue
        for inner,extra in (outer.srcs,outer.srcs[::-1]):
            i = defs[inner]
            within = pg.ops[i]
            if within.code != 'add':
                continue
            for keep,remaining in (within.srcs,within.srcs[::-1]):
                start = max(defs[keep],defs[extra])+1
                for at in sorted({max(i,start),j}):
                    middle = SSAOp('add',inner,(keep,extra))
                    end = SSAOp('add',outer.dest,(inner,remaining))
                    ops = list(pg.ops)
                    ops[j] = end
                    del ops[i]
                    ops.insert(at-(at>i),middle)
                    yield ('rotate',inner,keep,at), SSAProgram(ops,pg.outputs)


def main():
    reference, destination, seconds, cap = sys.argv[1:]
    seconds = float(seconds)
    cap = int(cap)
    start = time.monotonic()
    control = parse_ir_to_ssa((WORK/'control.ir').read_text())[0]
    old_math,old_routes = signature(control)
    root = parse_ir_to_ssa(Path(reference).read_text())[0]
    seed_math, _ = signature(root)
    first = list(moves(root,14))+list(rotations(root))
    first.sort(key=lambda pair: -pair[0][0] if isinstance(pair[0][0],int) else -150)
    splits = [item for item in first if isinstance(item[0][0],int) and item[0][0] >= 92]
    rng = random.Random(479)
    def joint_changes():
        for k, pg in itertools.cycle(splits):
            pool = list(moves(pg,6))
            for l, child in rng.sample(pool,min(4,len(pool))):
                yield ('pair',k,l), child

    sequence = itertools.chain(first, joint_changes())
    tested = 0
    visited = set()
    for key,pg in sequence:
        if time.monotonic()-start >= seconds:
            break
        pg = canonicalize_ssa(pg)
        if tuple(pg.ops) in visited:
            continue
        visited.add(tuple(pg.ops))
        math,routes = signature(pg)
        if math == seed_math or [x[0] for x in math] == [x[0] for x in old_math] or routes == old_routes:
            continue
        tested += 1
        score = check(pg,Path(destination),cap)
        if score is not None:
            print('witness',key,score,'trial',tested,flush=True)
            cap = score
    print('tested',tested,'end cutoff',cap,flush=True)


if __name__ == "__main__":
    main()
