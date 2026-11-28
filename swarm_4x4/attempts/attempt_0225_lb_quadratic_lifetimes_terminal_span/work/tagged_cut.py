"""Replay tagged suffix contributions with exact binary elimination."""
from collections import Counter
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
root = here.parents[2]
replay = next((root / 'attempts').glob('attempt_0098_*/work/dependency_paths.py'))
sys.path.insert(0, str(replay.parent))
from dependency_paths import bits, build, rank_mod

TIERS = (1, 4, 9, 16, 25)

def test(path):
    cost, states, args, kinds, dsts, quad, ends, linear = build(path, with_linear=True)
    uses = list(args)
    counts = Counter()
    maxima = Counter()
    for cut, mem in enumerate(states):
        tag = Counter()
        for i, v in enumerate(ends):
            tag[v] ^= 1 << i
        residual = [quad[v] for v in ends]
        products = []
        for j in reversed(uses[cut:]):
            if kinds[j] == 'mul':
                products.append(quad[j])
                for i in bits(tag[j]):
                    residual[i] ^= quad[j]
            else:
                for v, _ in args[j]:
                    tag[v] ^= tag[j]
        sources = list(mem.items())
        audit = [0] * len(ends)
        for _, v in sources:
            for i in bits(tag[v]):
                audit[i] ^= quad[v]
        assert audit == residual
        plain = rank_mod(products, [quad[v] for v in ends])
        exact = rank_mod([], residual)
        assert exact >= plain
        counts['strict_cuts'] += exact > plain
        maxima['untagged'] = max(maxima['untagged'], plain)
        maxima['tagged'] = max(maxima['tagged'], exact)
        for tier in TIERS:
            # Give finalized exits the value for free.
            free = [quad[v] for v in ends if v <= cut]
            free += [quad[v] for a, v in sources if a <= tier]
            plain_paid = rank_mod(products + free, [quad[v] for v in ends])
            exact_paid = rank_mod(free, residual)
            high = len({v for j in uses[cut:] for v, a in args[j]
                        if a > tier and v <= cut and quad[v]})
            assert plain_paid <= exact_paid <= high
            counts[f'strict_{tier}'] += exact_paid > plain_paid
            if exact_paid > plain_paid:
                print('strict', path.name, cut, tier, plain_paid, exact_paid, high)
            maxima[f'gain_{tier}'] = max(maxima[f'gain_{tier}'], exact_paid-plain_paid)
            maxima[f'plain_{tier}'] = max(maxima[f'plain_{tier}'], plain_paid)
            maxima[f'tagged_{tier}'] = max(maxima[f'tagged_{tier}'], exact_paid)
    print(path.name, cost, dict(counts), dict(maxima), flush=True)

if __name__ == '__main__':
    paths = [here.parent / 'candidate/best_4x4.ir',
             root.parent / 'matmul/submissions/best_667.ir']
    paths += sorted((root / 'attempts').glob('attempt_0112_*/work/best_r25.ir'))
    paths += sorted((root / 'attempts').glob('attempt_0159_*/work/*706*.ir'))
    for path in list(map(Path, sys.argv[1:])) or paths:
        test(path)
