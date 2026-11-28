"""Try one boundary at a time, keeping every incumbent SSA edge."""
import argparse
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import random
import sys
import time

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[2]
sys.path[:0] = [str(ROOT.parent), str(next(ROOT.glob("attempts/attempt_0075*/work")))]
import exact_alloc as alloc

base, _ = alloc.parse_ir_to_ssa((WORK / "control.ir").read_text())
ops = base.ops
tags = alloc.decompile_semantics(base)
producer = {op.dest: i for i, op in enumerate(ops)}
deps = [set(producer[src] for src in op.srcs if src in producer) for op in ops]
uses = defaultdict(set)
for i, op in enumerate(ops):
    for src in op.srcs:
        if tags[src][0] != "C":
            uses[tags[src]].add(i)
products = [i for i, op in enumerate(ops) if op.code == "mul"]
panels = [products[i:i+4] for i in range(0,64,4)]

def release(order):
    pos = {i: p for p, i in enumerate(order)}
    return [(tag, max(steps), last) for tag, steps in sorted(uses.items())
            if (last := max(pos[i] for i in steps)) < max(steps)]

def bounds(seam):
    lo = panels[seam-1][-1]+1 if seam else 0
    hi = panels[seam+1][-1]+1
    while hi < len(ops) and ops[hi].code == "add":
        hi += 1
    return lo, hi

def finish(lo, hi, traversal, mode, rng):
    waiting = set(range(lo, hi))
    order = []
    def place(i):
        if i in waiting:
            for d in sorted(deps[i] & waiting):
                place(d)
            waiting.remove(i)
            order.append(i)
    for slot, p in zip(sorted(traversal), traversal):
        choices = [i for i in sorted(waiting) if ops[i].code != "mul" and not deps[i] & waiting]
        for i in choices:
            if ((mode == "eager" and ops[i].code == "add")
                or (mode == "stable" and i < slot)
                or (mode == "random" and rng.random() < .42)):
                place(i)
        place(p)
        if mode == "drain":
            for i in sorted(waiting):
                if ops[i].code == "add" and not deps[i] & waiting and any(d in order for d in deps[i]):
                    place(i)
    for i in sorted(waiting):
        place(i)
    assert [i for i in order if ops[i].code == "mul"] == list(traversal)
    return (*range(lo), *order, *range(hi,len(ops)))

def shuffles(left, right):
    for mask in combinations(range(8), 4):
        membership = [i in mask for i in range(8)]
        if sum(a != b for a,b in zip(membership,membership[1:])) < 2:
            continue
        a, b = iter(left), iter(right)
        yield tuple(next(a if x else b) for x in membership)

def generate(family, rng):
    seams = [12,13,14,8,9,10,4,5,6,0,1,2,3,7,11]
    if family == "pilot":
        for seam in seams[:3]:
            left,right = panels[seam:seam+2]
            yield seam,tuple(right[:1]+left[:1]+right[1:]+left[1:]),"drain"
            yield seam,tuple(left[:1]+right+left[1:]),"stable"
    elif family == "shuffle":
        for seam in seams:
            options = list(shuffles(*panels[seam:seam+2]))
            rng.shuffle(options)
            for traversal in options:
                for mode in ("drain","stable","eager"):
                    yield seam,traversal,mode
    else:
        # Choose a row ribbon crossing one seam, then complete both columns.
        options = []
        for seam in seams:
            left,right = panels[seam:seam+2]
            row = lambda i: tags[ops[i].dest][1]//4
            for size in (1,2,3):
                for rows in combinations(range(4),size):
                    prefix = sorted([i for i in left+right if row(i) in rows], key=lambda i: (row(i),i))
                    rest = [i for i in left+right if i not in prefix]
                    for ribbon in (prefix,prefix[::-1]):
                        for traversal in (ribbon+rest,rest+ribbon):
                            for mode in ("drain","stable","random"):
                                options.append((seam,tuple(traversal),mode))
        rng.shuffle(options)
        yield from options

def run(args):
    start = time.monotonic()
    rng = random.Random(279)
    seen = set()
    counts = Counter()
    best = (float("inf"),0)
    for seam,traversal,mode in generate(args.family,rng):
        if time.monotonic()-start >= args.seconds:
            break
        left = set(panels[seam])
        side = [i in left for i in traversal]
        if sum(a != b for a,b in zip(side,side[1:])) < 2:
            continue
        order = finish(*bounds(seam),traversal,mode,rng)
        early = release(order)
        if not early or order in seen:
            continue
        seen.add(order)
        trace = alloc.canonicalize_ssa(alloc.SSAProgram([ops[i] for i in order],base.outputs))
        addr,cost,exact = alloc.solve_tier_exact(trace,max_tier=7,time_limit=.9)
        counts["optimal" if exact else "unresolved"] += 1
        if not addr:
            continue
        counts[cost] += 1
        ir = alloc.emit_ir_from_ssa(trace,addr)
        assert alloc.verify_and_score_ir(ir) == cost
        gain = max(old-new for _,old,new in early)
        print("probe",seam,mode,cost,exact,flush=True)
        if (cost,-gain) < best:
            best = (cost,-gain)
            (WORK / f"{args.family}.ir").write_text(ir)
            (WORK / f"{args.family}.order").write_text(" ".join(map(str,order))+"\n")
            print("BEST",cost,seam,bounds(seam),traversal,mode,early,exact,flush=True)
    print("DONE",len(seen),best,sorted(counts.items(),key=str),flush=True)

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("family",choices=("pilot","shuffle","ribbon"))
    ap.add_argument("--seconds",type=float,default=120)
    run(ap.parse_args())
