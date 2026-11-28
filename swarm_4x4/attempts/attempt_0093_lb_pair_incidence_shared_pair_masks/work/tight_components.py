"""Classify the tight path and cycle tags under saturated binary ranks."""
from collections import Counter
from itertools import product

parity = [[(f & a).bit_count() % 2 for a in range(16)] for f in range(16)]


def mask_ok(mask, cycle):
    if cycle and all(mask):
        return False
    if cycle:
        i = mask.index(0)
        mask = mask[i+1:] + mask[:i+1]
    run = 0
    for bit in mask + [0]:
        if bit:
            run += 1
        elif run % 2 == 0 and run:
            return False
        else:
            run = 0
    return True


def nonsingular_active(edges, cycle, mask):
    vertices = edges if cycle else edges + 1
    rows = [0] * vertices
    for i in range(edges):
        if mask >> i & 1:
            j = (i + 1) % vertices
            rows[i] ^= 1 << j
            rows[j] ^= 1 << i
    active = sum(row != 0 for row in rows)
    basis = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return len(basis) == active


def tight(edges, cycle):
    masks = {i for i in range(1 << edges)
             if mask_ok([(i >> j) & 1 for j in range(edges)], cycle)}
    for tail in product(range(1, 16), repeat=edges-2):
        tags = (1, 2) + tail  # GL(4,2) normalizes the first independent pair
        if any(tags[i] == tags[i+1] for i in range(edges-1)):
            continue
        if cycle and tags[0] == tags[-1]:
            continue
        active = [sum(parity[f][a] << i for i, a in enumerate(tags)) for f in range(1, 16)]
        if all(m in masks for m in active):
            inactive = [sum(not ((m >> i & 1) or (m >> ((i-1) % edges) & 1))
                            for i in range(edges)) if cycle else int(m == 0)*5 for m in active]
            yield tags, max(inactive)


if __name__ == "__main__":
    for edges, cycle in ((4, False), (4, True), (6, True)):
        for m in range(1 << edges):
            mask = [(m >> j) & 1 for j in range(edges)]
            assert mask_ok(mask, cycle) == nonsingular_active(edges, cycle, m)
    for edges, cycle in ((4, False), (6, True)):
        rows = list(tight(edges, cycle))
        print(edges, cycle, len(rows), Counter(inactive for _, inactive in rows))
        for row in rows[:8]:
            print(row)
