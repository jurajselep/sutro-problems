"""Move globally shared addition slots and solve the complete inventory LP/MIP."""
import argparse
from collections import Counter
import random
import time

from flow import parser, solve
from pilot import WORK, ea


def cut_origins(path, panel):
    pg, _ = ea.parse_ir_to_ssa(path.read_text())
    sem = ea.decompile_semantics(pg)
    count = Counter()
    g = 0
    for op in pg.ops:
        if op.code == "add" and sem[op.dest][1] in panel:
            count[g] += 1
        else:
            g += 1
    return count, g


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seconds", type=float, default=100)
    ap.add_argument("--width", type=int, default=3)
    ap.add_argument("--moves", type=int, default=1)
    ap.add_argument("--anchor", default="control.ir")
    ap.add_argument("--label", default="shift")
    ap.add_argument("--target", default="664")
    ap.add_argument("--panel", default="0,4,8,12,13")
    args = ap.parse_args()
    anchor = WORK/args.anchor
    panel = tuple(map(int,args.panel.split(",")))
    origins, end = cut_origins(anchor,panel)
    variants = [(g,d) for g in origins
                for d in range(max(1,g-args.width), min(end,g+args.width)+1) if d != g]
    rng = random.Random(329)
    if args.moves == 1:
        domains = [[v] for v in variants]
    else:
        samples = set()
        for _ in range(30000):
            x = tuple(sorted(rng.sample(variants,args.moves)))
            if not all(k <= origins[g] for g,k in Counter(g for g,_ in x).items()):
                continue
            if {g for g,_ in x} & {d for _,d in x}:
                continue
            samples.add(x)
        domains = sorted(samples)
    rng.shuffle(domains)
    deadline = time.monotonic() + args.seconds
    counter = Counter()
    best = int(args.target) + 1
    for index, shift in enumerate(domains):
        if time.monotonic() >= deadline:
            break
        opts = parser().parse_args(["--anchor",str(anchor), "--panel",args.panel,
                              "--target",str(best-1),"--seconds","3",
                              "--output",str(WORK/(args.label+"-best.ir"))])
        opts.shift = shift
        opts.relax = True
        stat, objective = solve(opts)
        counter[f"lp (status {stat})"] += 1
        if stat != 0:
            continue
        opts.relax = False
        opts.highs = True
        result, score = solve(opts)
        counter[f"mip (status {result})"] += 1
        if result == "witness":
            print("improvement",index,"shift",shift,"score",score,flush=True)
            best = score
        if index % 10 == 0:
            print("progress",index,counter,flush=True)
    print("totals", len(domains), counter, flush=True)


if __name__ == "__main__":
    main()
