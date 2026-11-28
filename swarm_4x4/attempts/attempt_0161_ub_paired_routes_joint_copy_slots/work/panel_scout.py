"""Jointly permute two neighboring late B panels and reprice fork routes."""
import argparse
from itertools import permutations, product
from pathlib import Path
import random

import numpy as np

from budget_master import run
from search_scipy import W, Model
from semantic_scout import Trace, Transport, shape


def blocks(order, column):
    products = [i for i, key in enumerate(order)
                if key[1] % 4 == column and key[2] == 8]
    start, finish = products[0], products[-1]+1
    while finish < len(order) and order[finish][1] % 4 == column:
        finish += 1
    pieces = [order[a:b] for a, b in zip(products, products[1:]+[finish])]
    assert all(all(key[1] % 4 == column for key in piece) for piece in pieces)
    return start, finish, pieces


def scan(seed, guide_seed, guide_dual, width, limit):
    reference = Trace(seed)
    guide_trace = Trace(guide_seed)
    guide = Transport(Model(guide_seed, shape(guide_seed)), guide_trace.order,
                      np.load(guide_dual))
    b2 = blocks(reference.order, 2)
    b1 = blocks(reference.order, 1)
    assert b2[1] == b1[0]
    left = reference.order[:b2[0]]
    tail = reference.order[b1[1]:]
    tmp = W / "panel_scan.ir"
    choices = list(permutations(range(4)))
    pool = []
    exact_screens = 0
    for seq2, seq1 in product(choices, repeat=2):
        if seq2 == seq1 == (0,1,2,3):
            continue
        order = left + [v for i in seq2 for v in b2[2][i]] + [
            v for i in seq1 for v in b1[2][i]
        ] + tail
        assert reference.legal(order,reference.ops)
        ir = reference.emit(order,reference.ops)
        if ir is None:
            continue
        tmp.write_text(ir)
        m = Model(tmp,shape(tmp))
        trials = []
        for mix in (.2,.5,.8):
            prices = guide.move(m,order,mix)
            bound = m.price(prices,width)[0].sum()-prices@m.cap
            trials.append((bound,mix,prices))
        bound, _, prices = max(trials,key=lambda trial: trial[0])
        if bound > 664.00001:
            exact_screens += 1
        else:
            pool.append((bound,seq2,seq1,ir,prices))
    print("panels", len(pool), "below cutoff;", exact_screens, "screened", flush=True)
    rng = random.Random(161)
    rng.shuffle(pool)
    selected = []
    for merit in (664, 662.5, 661, 659, 657, 655, 653):
        selected.extend(sorted(pool,key=lambda r: abs(r[0]-merit))[:max(1,limit//7)])
    distinct = {(x[1],x[2]):x for x in selected}
    for i, (bound, seq2, seq1, ir, prices) in enumerate(distinct.values()):
        label = f"panels_{i:03}"
        file = W / f"{label}_seed.ir"
        file.write_text(ir)
        print("panel candidate", label, seq2, seq1, bound, flush=True)
        cost = run(file,shape(file),width,664,label,limit=2000,dual=prices)
        if cost is not None and cost < 665:
            (W/"improvement.ir").write_text((W/f"{label}_budget_{cost}.ir").read_text())
            break


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("seed",type=Path)
    cli.add_argument("guide_seed",type=Path)
    cli.add_argument("guide_dual",type=Path)
    cli.add_argument("--width",type=int,default=2)
    cli.add_argument("--limit",type=int,default=56)
    args = cli.parse_args()
    scan(args.seed,args.guide_seed,args.guide_dual,args.width,args.limit)
