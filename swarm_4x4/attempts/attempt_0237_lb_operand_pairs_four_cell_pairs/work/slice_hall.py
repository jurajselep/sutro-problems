"""Require exact-product event matchings for each four-coordinate matrix slice."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
import sys

from match448 import hall


def coefficient(u, v, i, j):
    return ((u >> i & 1) & (v >> j & 1)) ^ ((u >> j & 1) & (v >> i & 1))


def partners(i):
    if i < 16:
        return [16 + 4 * (i % 4) + j for j in range(4)]
    return [4 * j + (i - 16) // 4 for j in range(4)]


def rank(vectors):
    pivots = {}
    for v in vectors:
        while v:
            bit = v.bit_length()
            if bit not in pivots:
                pivots[bit] = v
                break
            v ^= pivots[bit]
    return len(pivots)


def physical_control(path):
    lines = path.read_text().splitlines()
    mem = {int(a): 1 << i for i, a in enumerate(lines[0].split(','))}
    events = []
    for line in lines[1:-1]:
        opcode, arg = line.split()
        dst, *src = map(int, arg.split(','))
        values = [mem[a] for a in src]
        if opcode == 'mul':
            events.append(((values[0], values[1]),))
            mem[dst] = 0
        else:
            mem[dst] = values[0] if opcode == 'copy' else values[0] ^ values[1]
    return events


def stage_events(data, mode):
    mem = {a: 1 << (a - 1) for a in range(1, 33)}
    states = [mem.copy()]
    for opcode, dst, *src in data['ops']:
        if opcode == 'cancel':
            # Extra independent coordinates overapproximate the draft's span.
            mem[dst] = 1 << (32 + src[0])
        elif opcode == 'copy':
            mem[dst] = mem[src[0]]
        else:
            assert opcode == 'add'
            mem[dst] = mem[src[0]] ^ mem[src[1]]
        states.append(mem.copy())

    def tier(addr):
        return 0 if addr <= 4 else 1 if addr <= 9 else 2

    def pool(state, signature):
        return {(state[x], state[y]) for x, y in combinations(state, 2)
                if tuple(sorted((tier(x), tier(y)))) == signature}

    events = []
    for time, a, b in data['products']:
        state = states[time]
        signature = tuple(sorted((tier(a), tier(b))))
        if mode == 'fixed':
            events.append(((state[a], state[b]),))
        elif mode == 'same-tier':
            events.append(tuple(sorted(pool(state, signature))))
        else:
            assert mode == 'retimed'
            events.append(tuple(sorted(set().union(*(pool(s, signature) for s in states)))))
    return events


def masks_for(events, coordinates):
    cache = {}
    for event in events:
        if event not in cache:
            cache[event] = {sum(coefficient(u, v, i, j) << k
                                for k, (i, j) in enumerate(coordinates))
                            for u, v in event}
    return [cache[event] for event in events]


def coordinate_cut(masks, coordinates):
    combined = [sum(1 << i for i in range(len(coordinates))
                    if any(mask >> i & 1 for mask in opts)) for opts in masks]
    edges = {k: tuple(e for e, mask in enumerate(combined) if mask >> k & 1)
             for k in range(len(coordinates))}
    deficit, left, right = hall(edges)
    needed_neighbor_count = 0 if not deficit else right
    cut = next(([coordinates[k] for k in range(len(coordinates)) if subset >> k & 1]
                for subset in range(1, 1 << len(coordinates)) if subset.bit_count() == left
                and sum(bool(mask & subset) for mask in combined) == needed_neighbor_count), [])
    assert bool(deficit) == bool(cut)
    return deficit, cut


def block_coordinates(k):
    return [(4 * i + k, 16 + 4 * k + j) for i in range(4) for j in range(4)]


def analyze(events):
    slices = []
    flexible = any(len(event) != 1 for event in events)
    for i in range(32):
        coordinates = [(i, j) for j in partners(i)]
        masks = masks_for(events, coordinates)
        deficit, cut = coordinate_cut(masks, coordinates)
        # This rank bound allows every pair of each event independently.
        slice_rank = rank(mask for options in masks for mask in options)
        all_coordinate_rank = rank(
            mask for options in masks_for(list(set(events)), [(i, j) for j in range(32)])
            for mask in options)
        slices.append(dict(input=i, deficit=deficit, cut=cut,
                           slice_rank=slice_rank, all_coordinate_rank=all_coordinate_rank))
    blocks = []
    for k in range(4):
        coordinates = block_coordinates(k)
        masks = masks_for(events, coordinates)
        deficit, cut = coordinate_cut(masks, coordinates)
        blocks.append(dict(k=k, deficit=deficit, cut=cut,
                           rank=rank(mask for options in masks for mask in options)))
    return dict(events=len(events), flexible=flexible, slices=slices, blocks=blocks)



if __name__ == '__main__':
    results = {}
    control = analyze(physical_control(Path(sys.argv[1])))
    assert all(x['deficit'] == 0 and x['slice_rank'] == 4 for x in control['slices'])
    assert all(x['deficit'] == 0 and x['rank'] == 16 for x in control['blocks'])
    results['665 control'] = control
    for path in sorted(Path(sys.argv[2]).glob('anchor-*.json')):
        data = json.loads(path.read_text())
        for mode in ('fixed', 'same-tier', 'retimed'):
            results[f'{path.stem} {mode}'] = analyze(stage_events(data, mode))
    for name, result in results.items():
        print(name, 'Hall deficits', dict(sorted(Counter(x['deficit'] for x in result['slices']).items())),
              'all-coordinate rank < 4', sum(x['all_coordinate_rank'] < 4 for x in result['slices']),
              'block deficits', [x['deficit'] for x in result['blocks']], file=sys.stderr)
    print(json.dumps(results, indent=2))
