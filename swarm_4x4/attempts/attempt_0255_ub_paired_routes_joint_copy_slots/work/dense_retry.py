"""Price extra copy slots and unrestricted replica width on the closest cutoffs."""
from collections import Counter
from pathlib import Path
import time

import numpy as np

from budget_master import enumerate_routes, solve
from search_scipy import W, Model, dyadic_bound, search
from semantic_scout import Trace, Transport, shape


def finalists():
    options = []
    for name in ('pairs','cached_pairs','finish_pairs','chains','cross','trees','paired_trees'):
        for line in (W/f'{name}.log').read_text().splitlines():
            if line.startswith('replay '):
                _,label,bound,scale = line.split()
                options.append((int(bound)/int(scale),label))
    seen = set()
    for value,label in sorted(options):
        path = W/f'{label}_seed.ir'
        trace = Trace(path)
        key = tuple(trace.order)
        if key not in seen:
            seen.add(key)
            yield value,label,path,trace


def main():
    start = time.monotonic()
    count = 0
    for value,label,path,trace in finalists():
        if time.monotonic()-start > 85 or count >= 16:
            break
        count += 1
        old = Model(path,shape(path))
        # Three free copy slots in every gap, together with every mask of
        # seven distinct tiers. This is a different capacity neighborhood.
        extra = Counter({i:3 for i in range(113)})
        new = Model(path,extra)
        dual = np.load(W/f'{label}_dual.npy')
        x = Transport(old,trace.order,dual)
        warm = max((x.move(new,trace.order,mix) for mix in (0.,.5,1.)),
                   key=lambda d:dyadic_bound(new,d,7)[0])
        trial = f'dense_{count:02}'
        print('dense trial',trial,label,value,flush=True)
        result = search(path,extra,7,35,trial,warm=warm,cutoff=664)
        if result[2] <= 664:
            break
        if result[0] <= 664:
            saved = W/f'{trial}_dual.npy'
            dual = np.load(saved) if saved.exists() else warm
            num,ready,trunc = enumerate_routes(new,dual,7,664,5000)
            print('dense integral',trial,num,len(new.columns),trunc,flush=True)
            if ready and solve(new,664,7,trial):
                break
    print('dense finalists processed',count,flush=True)


if __name__ == '__main__':
    main()
