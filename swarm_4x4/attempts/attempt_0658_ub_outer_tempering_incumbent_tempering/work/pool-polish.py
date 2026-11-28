from itertools import groupby
from pathlib import Path
import json
import sys

from polish import solve, work

def candidates(prefix):
    best = work / f'{prefix}-best.ir'
    changed = work / f'{prefix}.ir'
    seen = set()
    for path in [best, changed]:
        if path.is_file() and (text := path.read_text()) not in seen:
            seen.add(text)
            yield path
    pool = [p for p in work.glob(f'{prefix}-pool-*.ir') if not p.stem.endswith('-exact')]
    def rank(path):
        cost, index = path.stem.rsplit('-', 2)[-2:]
        return int(cost), int(index)
    for _, group in groupby(sorted(pool, key=rank), key=lambda p: rank(p)[0]):
        for path in list(group)[::2]:
            text = path.read_text()
            if text not in seen:
                seen.add(text)
                yield path

if __name__ == '__main__':
    from itertools import islice
    limit = int(sys.argv[1])
    for prefix in sys.argv[2:]:
        for path in islice(candidates(prefix), limit):
            print(json.dumps(solve(path)), flush=True)
