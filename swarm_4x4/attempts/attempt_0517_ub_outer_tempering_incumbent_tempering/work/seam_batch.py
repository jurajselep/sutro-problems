"""Try the same semantic two-cut move across varied graph neighborhoods."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import contextlib
import io
import json
from pathlib import Path
import random

from audit import arithmetic, records
from seam import solve, parse_ir_to_ssa, decompile_semantics, addr_cost
from score import score_4x4


def select(ir):
    p, alloc = parse_ir_to_ssa(ir)
    tags = decompile_semantics(p)
    locations = {tags[o.dest]: i for i, o in enumerate(p.ops) if o.code != "copy"}
    reader_profile = tuple((tags[o.dest], tuple(addr_cost(alloc[v]) for v in o.srcs))
                           for o in p.ops if o.code == "copy"
                           or tags[o.dest][:2] in (("C",2),("C",10)))
    return p, tags, locations, reader_profile


def task(job):
    ident, ir, serial, cfg = job
    output = io.StringIO()
    with contextlib.redirect_stdout(output):
        child = solve(ir, cfg)
    return ident, serial, vars(cfg), output.getvalue(), child


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("archive",type=Path)
    parser.add_argument("prefix",type=Path)
    parser.add_argument("--parents",type=int,default=12)
    parser.add_argument("--time",type=float,default=4)
    parser.add_argument("--workers",type=int,default=3)
    parser.add_argument("--tier-radius",type=int,default=7)
    parser.add_argument("--tier-budget",type=int)
    parser.add_argument("--a-relays",action="store_true")
    parser.add_argument("--mobile-relay",action="store_true")
    args = parser.parse_args()
    data = list(records(args.archive))
    orders = {arithmetic(ir) for _,cost,ir in data if cost==665}
    rng = random.Random(517)
    root, rest = data[0], data[1:]
    rng.shuffle(rest)
    profiles = set()
    jobs = []
    for ident,cost,ir in [root,*rest]:
        if cost != 665:
            continue
        p,tags,loc,profile = select(ir)
        if profile in profiles:
            continue
        profiles.add(profile)
        cuts = [
            ((2,8),(10,8),2,4,(28,29,30,31)),
            ((2,10),(10,10),2,4,(29,30,31)),
            ((2,14),(10,14),3,4,(14,29,30,31)),
        ]
        for (c0,m0),(c1,m1),lead,tail,owners in cuts:
            if args.a_relays:
                owners = tuple(sorted(set(owners) | {3,7,11}))
            x,y = sorted((loc["C",c0,m0],loc["C",c1,m1]))
            windows = [(max(0,x-lead),min(len(p.ops),x+tail)),
                       (max(0,y-lead),min(len(p.ops),y+tail))]
            if windows[0][1] > windows[1][0]:
                continue
            for mode in ("cap", "invert"):
                cap = 664 if mode == "cap" else 665
                # Invert the same reduction-mask pair, while allowing their local
                # prerequisite packet to move to the opposite cut.
                mobile = [i for a,b in windows for i in range(a,b)
                          if tags[p.ops[i].dest] in
                          {( "C",c,m) for c in (c0,c1) for m in (8,10,14,15)}]
                if args.mobile_relay:
                    mobile.extend(i for a,b in windows for i in range(a,b)
                                  if p.ops[i].code == "copy" and tags[p.ops[i].dest] == ("B",3,2))
                cfg = argparse.Namespace(window=windows,root=owners,pin=ident!=0,
                    mobile=mobile,invert=None if mode=="cap" else (x,y),
                    cap=cap,time=args.time,tier_radius=args.tier_radius,tier_budget=args.tier_budget)
                jobs.append((ident,ir,len(jobs),cfg))
        if len(profiles) >= args.parents:
            break
    tally = Counter()
    with args.prefix.with_suffix(".log").open("w") as log,          args.prefix.with_suffix(".irs").open("w") as archive,          args.prefix.with_suffix(".edges").open("w") as edges,          ProcessPoolExecutor(max_workers=args.workers) as pool:
        next_id = max(i for i,_,_ in data)+1
        for source, serial, cfg, stats, child in pool.map(task,jobs):
            print(source,serial,json.dumps(cfg),stats.strip(), file=log,flush=True)
            tally[cfg["cap"],stats.split()[1]] += 1
            if child is None:
                continue
            score = score_4x4(child)
            key = arithmetic(child)
            if score < 665:
                name = -score
                args.prefix.with_suffix(".exit.ir").write_text(child)
            elif key not in orders:
                orders.add(key)
                name = next_id
                next_id += 1
            else:
                continue
            print(f"IR {name} {score}\n{child}END",file=archive,flush=True)
            print(source,name,serial,file=edges,flush=True)
        print("DONE",len(profiles),len(jobs),dict(tally),file=log,flush=True)


if __name__ == "__main__":
    main()
