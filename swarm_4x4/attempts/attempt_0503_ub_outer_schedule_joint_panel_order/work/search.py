"""Launch the frontier DP and replay each selected changed order with exact coloring."""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path
import os
import random
import subprocess
import sys

WORK = Path(__file__).resolve().parent
SWARM = WORK.parents[2]
sys.path.insert(0, str(SWARM / "attempts/attempt_0075_ub_outer_tempering_incumbent_tempering/work"))
import exact_alloc as ea


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("anchor", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--lengths", default="8,11,14")
    parser.add_argument("--step", type=int, default=3)
    parser.add_argument("--limit", type=int, default=30000)
    parser.add_argument("--halo", type=int, default=0)
    parser.add_argument("--samples", type=int, default=4)
    parser.add_argument("--cutoff", type=int, default=665)
    parser.add_argument("--windows", default="")
    parser.add_argument("--max-cases", type=int, default=100000)
    parser.add_argument("--no-exact", action="store_true")
    parser.add_argument("--weight", type=int, default=-1)
    parser.add_argument("--band", type=int, default=0)
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--wide-halo", action="store_true")
    parser.add_argument("--chains", default="")
    parser.add_argument("--index", type=int, default=0)
    parser.add_argument("--radius", type=int, default=0)
    parser.add_argument("--max-moves", type=int, default=99)
    parser.add_argument("--islands", type=int, default=0)
    parser.add_argument("--island-gap", type=int, default=14)
    args = parser.parse_args()
    pg, addr = ea.parse_ir_to_ssa(args.anchor.read_text())
    n,birth,end,reads,_,_ = ea.extract_liveness_and_cliques(pg)
    assert max(reads) < 16 and all(reads) and all(b<e for b,e in zip(birth,end))
    tiers = [ea.addr_cost(addr[v]) for v in range(n)]
    m = len(pg.ops)
    rng = random.Random(503 + args.index)
    if args.windows:
        windows = [tuple(map(int, x.split(":"))) for x in args.windows.split(",")]
    else:
        windows = [(left, left+size) for size in map(int,args.lengths.split(","))
                   for left in range(0,m-size+1,args.step)]
        rng.shuffle(windows)
    if args.islands:
        island_sets = [
            (a,b,c,d) for a,b in windows
            for c in range(b+args.island_gap,min(m-args.islands,a+127-args.islands)+1,args.step)
            for d in [c+args.islands]
        ]
        rng.shuffle(island_sets)
    else:
        island_sets = [(a,b) for a,b in windows]
    chains = [tuple(map(int,chain.split(":"))) for chain in args.chains.split(",") if chain]
    constraints = [pair for chain in chains for pair in zip(chain,chain[1:])]
    cases = []
    for islands in island_sets:
        left,right = islands[0],islands[-1]
        eligible = [v for v in range(n) if birth[v] <= left < end[v]
                    and (args.wide_halo or any(v in op.srcs for a,b in zip(islands[::2],islands[1::2]) for op in pg.ops[a:b]))]
        if args.halo < 0:
            profiles = [tuple(eligible)]
        elif args.halo:
            profiles = list(combinations(eligible,args.halo))
            rng.shuffle(profiles)
            profiles = profiles[:args.samples]
        else:
            profiles = [()]
        assert 0 <= left < right <= m and right-left < 128
        assert all(left <= i < right and left <= j < right for i,j in constraints)
        pairs = [x for pair in constraints for x in pair]
        cases += [(left,right,args.cutoff,args.limit,args.weight,args.band,args.seed,args.radius,args.max_moves,
                   len(p),*p,len(constraints),*pairs,
                   len(islands)//2,*islands) for p in profiles]
    cases = cases[:args.max_cases]
    rows = [(n,m,len(cases)), *zip(birth,end,reads,tiers)]
    rows += [(len(src), *src) for op in pg.ops for src in [tuple(dict.fromkeys(op.srcs))]]
    rows += cases
    data = "".join(" ".join(map(str,row))+"\n" for row in rows)
    request = args.output.with_suffix(".input")
    request.write_text(data)
    stats = Counter()
    best = (10**6,10**6)
    seen = {}
    base_order = tuple(range(m))
    with request.open() as source, subprocess.Popen([WORK/os.environ.get("SUTRO_DP_BINARY","frontier_v4")], stdin=source,
                                                   stdout=subprocess.PIPE, text=True) as proc:
        for line in proc.stdout:
            l,r,nodes,hits,capped,cost,*payload = map(int,line.split())
            stats["windows"] += 1
            stats["nodes"] += nodes
            stats["hits"] += hits
            stats["capped"] += capped
            stats["no_witness"] += cost<0
            if cost < 0:
                print(l,r,nodes,hits,capped,cost,flush=True)
                continue
            order = base_order[:l] + tuple(payload[1:1+r-l]) + base_order[r:]
            trace = ea.canonicalize_ssa(ea.SSAProgram([pg.ops[i] for i in order], pg.outputs))
            sizes = ea.extract_liveness_and_cliques(trace)
            profile = payload[1+r-l:]
            colors = profile[:32] + [profile[32+i] for i in order]
            assignment = ea.color_tiers_fast(*sizes[:4], colors)
            ir = ea.emit_ir_from_ssa(trace,assignment)
            assert ea.verify_and_score_ir(ir) == cost
            if order in seen and (seen[order][1] or cost >= seen[order][0]):
                continue
            span = sum(e-b for b,e in zip(sizes[1],sizes[2]))
            exact = False
            if not args.no_exact and order != base_order:
                improved, score, exact = ea.solve_tier_exact(trace, max_tier=7, time_limit=0.8)
                if improved and score <= cost:
                    ir = ea.emit_ir_from_ssa(trace,improved)
                    assert ea.verify_and_score_ir(ir) == score
                    cost = score
            seen[order] = (cost,exact)
            stats[f"score_{cost}_exact_{int(exact)}"] += 1
            print(l,r,nodes,hits,capped,cost,span,exact,order != base_order,flush=True)
            if order != base_order and (cost,span) < best:
                best = (cost,span)
                args.output.write_text(ir)
                args.output.with_suffix(".order").write_text(" ".join(map(str,order))+"\n")
                print("best",best,flush=True)
        assert proc.wait() == 0
    print(dict(stats),flush=True)


if __name__ == "__main__":
    main()
