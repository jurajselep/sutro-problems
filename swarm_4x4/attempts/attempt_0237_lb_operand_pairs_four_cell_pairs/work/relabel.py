"""Seed-237 search over initial input labels in the stage-event relaxation."""
from itertools import combinations
import json
from pathlib import Path
from random import Random
import sys

from slice_hall import block_coordinates, coefficient, stage_events


def support(events):
    masks = [[0] * 32 for _ in range(32)]
    pools = {}
    for event_index, event in enumerate(events):
        pools[event] = pools.get(event, 0) | (1 << event_index)
    for event, occurrences in pools.items():
        for i, j in combinations(range(32), 2):
            if any(coefficient(u, v, i, j) for u, v in event):
                masks[i][j] |= occurrences
                masks[j][i] |= occurrences
    return masks


def score(block, num_events):
    owner = [0] * num_events
    seen = 0

    def visit(mask):
        nonlocal seen
        while unvisited := mask & ~seen:
            bit = unvisited & -unvisited
            seen |= bit
            event = bit.bit_length() - 1
            if not owner[event] or visit(owner[event]):
                owner[event] = mask
                return True
        return False

    matched = 0
    for mask in sorted(block, key=int.bit_count):
        seen = 0
        matched += visit(mask)
    return matched


def evaluate(masks, permutation, num_events):
    return [score([masks[permutation[i]][permutation[j]]
                   for i, j in block_coordinates(k)], num_events)
            for k in range(4)]


def search(masks, n, rng, attempts):
    best = list(range(32))
    best_scores = evaluate(masks, best, n)
    for attempt in range(attempts):
        if sum(best_scores) == 64:
            break
        if attempt % 250 == 0:
            perm = rng.sample(range(32), 32)
            scores = evaluate(masks, perm, n)
        i, j = rng.sample(range(32), 2)
        perm[i], perm[j] = perm[j], perm[i]
        candidate = evaluate(masks, perm, n)
        if sum(candidate) >= sum(scores):
            scores = candidate
            if sum(scores) > sum(best_scores):
                best = perm.copy()
                best_scores = scores
        else:
            perm[i], perm[j] = perm[j], perm[i]
    assert evaluate(masks, best, n) == best_scores
    return best, best_scores


if __name__ == '__main__':
    rng = Random(237)
    results = {}
    for path in sorted(Path(sys.argv[1]).glob('anchor-*.json')):
        data = json.loads(path.read_text())
        for mode in ('same-tier', 'retimed'):
            events = stage_events(data, mode)
            masks = support(events)
            labels, scores = search(masks, len(events), rng, int(sys.argv[2]))
            degrees = [sum(bool(m) for m in row) for row in masks]
            key = f'{path.stem} {mode}'
            results[key] = dict(labels=labels, scores=scores, support_degrees=degrees)
            print(key, scores, 'min degree', min(degrees), file=sys.stderr, flush=True)
    print(json.dumps(results, indent=2))
