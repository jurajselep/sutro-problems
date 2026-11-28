"""Deduplicate historical arithmetic traces, then reprice selected slot menus."""
from pathlib import Path
import os
import random
import sys
from concurrent.futures import ProcessPoolExecutor
from collections import Counter

from search import A, W, ea, Model, previous_dual, search, menu
import numpy as np

def examine(path):
    ir = path.read_text()
    score = ea.verify_and_score_ir(ir)
    if score>668:
        return
    program,_ = ea.parse_ir_to_ssa(ir)
    tags = ea.decompile_semantics(program)
    root = {r:r for r in range(32)}
    signature = []
    for op in program.ops:
        children = tuple(root[v] for v in op.srcs)
        if op.code=="copy":
            root[op.dest] = children[0]
        else:
            root[op.dest] = len(signature)+32
            if op.code in {"mul","add"}:
                children = tuple(sorted(children))
            signature.append((op.code,*children))
    return score,tuple(signature)

def job(args):
    i, path, kind, width, iterations, campaign = args
    print("seed",i,path,flush=True)
    return search(path,menu(path,kind),width,iterations,f"{campaign}_{i:03}")

def main():
    kind,limit,width,iterations,offset = sys.argv[1:]
    rng = random.Random(87)
    paths = {W/"control.ir"}
    sources = [
        ("0076",("mosaic*.ir","*665.ir","*666.ir")),
        ("0075",("s75*.ir","exact_best*.ir")),
        ("0079",("*.ir",)),
        ("0069",("*.ir","*665.ir")),
        ("0071",("*.ir",)),
        ("0085",("*.ir",)),
        ("0083",("*.ir",)),
    ]
    for attempt, patterns in sources:
        for root in A.glob(f"attempt_{attempt}*/work"):
            for pattern in patterns:
                paths.update(root.glob(pattern))
    paths = sorted(paths)
    rng.shuffle(paths)
    unique = {}
    for path in paths:
        try:
            row = examine(path)
        except (ValueError, AssertionError, KeyError, IndexError):
            continue
        if row is None:
            continue
        score,key = row
        if key not in unique or unique[key][0]>score:
            unique[key] = score,path
    pool = []
    for score,path in unique.values():
        m = Model(path,menu(path,kind))
        dual = previous_dual(m)
        lower = m.price(dual,int(width))[0].sum()-dual@m.cap
        pool.append((score, lower, rng.random(),path))
    print("corpus",len(paths),"unique",len(pool),"counts",dict(Counter(x[0] for x in pool)),flush=True)
    # Favor low scoring traces, then explore the widest gaps in the inherited price.
    pool.sort()
    work = [(i,path,kind,int(width),int(iterations),f"batch_{kind}_{width}")
            for i, (_,_,_,path) in enumerate(pool)
            if int(offset)<=i<int(offset)+int(limit)]
    (W/f"batch_{kind}_{width}.corpus").write_text("\n".join(str(x) for x in pool)+"\n")
    with ProcessPoolExecutor(max_workers=int(os.getenv("ROUTE_WORKERS","4"))) as executor:
        for _ in executor.map(job,work,chunksize=1):
            pass

if __name__=="__main__":
    main()
