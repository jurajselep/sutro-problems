"""Compose fixed-tier frontier replays along exact-scored tie schedules."""
import argparse
from collections import Counter
from pathlib import Path
import random
import time

from profile_dp import WORK, Window, ea, profile_path, replay


def fingerprint(pg):
    semantic = ea.decompile_semantics(pg)
    return tuple((op.code,semantic[op.dest]) for op in pg.ops)


def run(args):
    rng = random.Random(args.seed)
    anchor = args.anchor.read_text()
    pg,_ = ea.parse_ir_to_ssa(anchor)
    birth,end = ea.extract_liveness_and_cliques(pg)[1:3]
    best = ea.verify_and_score_ir(anchor),sum(e-b for b,e in zip(birth,end))
    pool = [anchor]
    seen = {fingerprint(pg)}
    stats = Counter()
    start = time.monotonic()
    for trial in range(args.trials):
        if time.monotonic()-start > args.seconds:
            break
        trace = pool[-1] if rng.random() < .65 else rng.choice(pool)
        pg,address = ea.parse_ir_to_ssa(trace)
        tiers = [ea.addr_cost(address[v]) for v in range(len(address))]
        if trial % 4 == 0:
            left,right = rng.choice([(32,53),(49,68),(60,82),(85,106),(91,111),
                                    (97,117),(102,125),(112,135),(119,137)])
        else:
            length = rng.randint(12,25)
            left = rng.randrange(len(pg.ops)-length+1)
            right = left+length
        win = Window(pg,left,right)
        graph = win.graph(args.nodes)
        if graph is None:
            stats["graph capped"] += 1
            continue
        stats["windows"] += 1
        paths = {tuple(range(right-left))}
        for draw in range(args.draws):
            if draw == 0:
                weights = [1] * len(tiers)
            else:
                weights = [rng.randrange(-3,12) for _ in tiers]
            if draw == args.draws-1:
                for v in rng.sample(range(len(tiers)),rng.randrange(1,9)):
                    tiers[v] = min(7,max(1,tiers[v]+rng.choice([-1,1])))
            label = profile_path(graph,tiers,weights,soft=draw==args.draws-1)
            if label is None or label[2] in paths:
                continue
            path = label[2]
            paths.add(path)
            key = fingerprint(win.reorder(path))
            if key in seen:
                continue
            seen.add(key)
            score,exact,span,ir = replay(win,path)
            stats[score,exact] += 1
            if ir and score <= 665:
                pool.append(ir)
                if (score,span) < best:
                    best = score,span
                    args.output.write_text(ir)
                    print("best",best,"trial",trial,"window",(left,right),
                          "path",path,"history",dict(stats),flush=True)
                if score < 665:
                    break
        if best[0] < 665:
            break
        if trial%25 == 24:
            print("progress",trial+1,best,dict(stats),flush=True)
    print("summary",best,"pool",len(pool),"seconds",round(time.monotonic()-start,2),
          dict(stats),flush=True)


if __name__=="__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--anchor", type=Path, default=WORK/"control.ir")
    parser.add_argument("--output", type=Path, default=WORK/"walk.ir")
    parser.add_argument("--nodes",type=int,default=25000)
    parser.add_argument("--trials",type=int,default=500)
    parser.add_argument("--draws",type=int,default=4)
    parser.add_argument("--seconds",type=int,default=150)
    parser.add_argument("--seed",type=int,default=443)
    run(parser.parse_args())
