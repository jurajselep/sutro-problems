"""Enumerate all permanent-write pairs and count only boundary-live addresses."""
import json
from itertools import combinations
from pathlib import Path

root = Path(__file__).resolve().parents[1]
lines = (root / 'candidate/best_4x4.ir').read_text().splitlines()
inputs = list(map(int, lines[0].split(',')))
outputs = list(map(int, lines[-1].split(',')))
ops = [tuple(map(int, line.split()[1].split(','))) for line in lines[1:-1]]
last = {instruction[0]: pc + 1 for pc, instruction in enumerate(ops)}
cuts = sorted(last[a] for a in outputs)

def footprint(ops, outputs, last, threshold, lo, hi):
    targets = {a for a in outputs if last[a] <= hi and (a <= threshold or last[a] > lo)}
    needed = targets.copy()
    for dst, *sources in reversed(ops[lo:hi]):
        needed.discard(dst)
        needed.update(sources)
    return needed, targets

for threshold in (4, 9, 16, 25):
    ranks = []
    for (i, lo), (j, mid) in combinations(enumerate(cuts, 1), 2):
        left, _ = footprint(ops, outputs, last, threshold, lo, mid)
        right, _ = footprint(ops, outputs, last, threshold, mid, len(ops))
        removed = 2 * threshold - sum(0 < a <= threshold for a in left) - sum(0 < a <= threshold for a in right)
        ranks.append((removed, i, j))
    proper = [r for r in ranks if r[2] < 16]
    print(threshold, 'pairs', len(ranks), 'strict nonterminal', sum(r[0] > 0 for r in proper),
          'best nonterminal', max(proper), 'at (3,11)', next(r[0] for r in ranks if r[1:] == (3,11)))
