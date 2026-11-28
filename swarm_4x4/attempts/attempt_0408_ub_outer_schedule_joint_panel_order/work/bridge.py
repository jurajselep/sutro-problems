"""Interleave a row ribbon through one boundary between complete inner panels.

Each trial moves a pair of contiguous ribbons in opposite directions across a
single seam. The rest of the operations keep their original relative order.
"""
import argparse
import random
from itertools import combinations

from panel import identity, ops, parents, products, scan

def bridges():
    for inner in (1, 2, 3):
        before = [i for i, tag in products.items() if tag[2] == inner-1]
        after = [i for i, tag in products.items() if tag[2] == inner]
        for rows_n in (1, 2):
            for rows in combinations(range(4), rows_n):
                left_rows = [i for i in before if products[i][0] in rows]
                right_rows = [i for i in after if products[i][0] in rows]
                for lsize in (1, 2, 3, 4):
                    for rsize in (1, 2, 3, 4):
                        lift = set(right_rows[:rsize])
                        for direction in ("release-left", "release-right"):
                            delay = set(left_rows[-lsize:])
                            if direction == "release-left":
                                delay = set(i for i in before[-8:] if products[i][0] not in rows)
                                delay = set(sorted(delay)[-lsize:])
                            for tail_policy in ("carry", "anchor"):
                                cut = min(delay)
                                hi = max(lift)+1
                                while hi < len(ops) and ops[hi].code == "add":
                                    hi += 1
                                window = set(identity[cut:hi])
                                packet = lift.copy()
                                for i in sorted(window, reverse=True):
                                    if i in packet:
                                        packet.update(parents[i] & window)
                                late = delay.copy()
                                for i in sorted(window):
                                    if parents[i] & late:
                                        late.add(i)
                                if packet & late:
                                    continue
                                middle = window - late - packet
                                if tail_policy == "carry":
                                    for i in sorted(middle):
                                        if ops[i].code == "add" and parents[i] & packet and not (parents[i] & middle):
                                            packet.add(i)
                                            middle.remove(i)
                                # Retain left-side survivors before the lifted ribbon;
                                # leave right-side survivors after the returning ribbon.
                                prefix = {i for i in middle if i <= before[-1]}
                                suffix = middle - prefix
                                order = (identity[:cut] + tuple(sorted(prefix)) + tuple(sorted(packet)) +
                                         tuple(sorted(late)) + tuple(sorted(suffix)) + identity[hi:])
                                idx = {i: j for j, i in enumerate(order)}
                                if all(idx[d] < idx[i] for i in window for d in parents[i]):
                                    yield (inner, rows, lsize, rsize, direction, tail_policy), order

if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--limit", type=int, default=650)
    args = ap.parse_args()
    trials = list(bridges())
    random.Random(408).shuffle(trials)
    scan(trials[:args.limit], "bridge")
