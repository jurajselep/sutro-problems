"""Find a cap-665 staggered route pair with both competing roots forked."""
import argparse
from pathlib import Path

import numpy as np

from budget_master import SCALE, enumerate_routes, solve
from search_scipy import Model, W, dyadic_bound, search
from semantic_scout import Trace, shape


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--prefix', default='pairs')
    p.add_argument('--trials', type=int, default=20)
    args = p.parse_args()
    root = W/'control.ir'
    control = Trace(root)
    first = [next(k for k in control.order if k[1]%4 == col and k[2] == 8)
             for col in (1,2)]
    original = tuple(control.order.index(k) for k in first)
    probes = []
    for p in sorted(W.glob(f'{args.prefix}_*_seed.ir')):
        trace = Trace(p)
        times = tuple(trace.order.index(k) for k in first)
        if times == original:
            continue
        frozen = W/f'{p.stem.removesuffix("_seed")}_dual.npy'
        if not frozen.exists():
            continue
        extra = shape(p)
        m = Model(p, extra)
        warm = np.load(frozen)
        num, _ = dyadic_bound(m, warm, 3)
        if num <= 665*SCALE:
            probes.append((sum(x==y for x,y in zip(times,original)), -num,p,times,warm))
    print('staggered cap-665 prospects',len(probes),flush=True)
    for _,neg,p,times,warm in sorted(probes)[:args.trials]:
        stem = f'tie_{p.stem.removesuffix("_seed")}'
        print('staggered pair',stem,original,times,'warm',-neg/SCALE,flush=True)
        extra = shape(p)
        search(p,extra,3,50,stem,warm=warm,cutoff=665)
        m = Model(p,extra)
        saved = W/f'{stem}_dual.npy'
        num,ready,truncated = enumerate_routes(m,np.load(saved) if saved.exists() else warm,
                                                3,665,3000)
        print('staggered menu',stem,num/SCALE,len(m.columns),truncated,flush=True)
        if ready and solve(m,665,5,stem,diversify=True,focus=(29,30)):
            return


if __name__ == '__main__':
    main()
