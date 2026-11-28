"""Exact output-support rank envelope at a cut before a permanent write."""
from itertools import combinations
from pathlib import Path

ALL = (1 << 16) - 1
RECTS = tuple((sum(1 << (4*i+j) for i in range(4) for j in range(4)
                   if r >> i & 1 and c >> j & 1),
               4*(r.bit_count() + c.bit_count()))
              for r in range(16) for c in range(16))

def suffix_bounds(mask, q):
    """Min rank minus residents/imports over hybrid quadratic ranks."""
    size = mask.bit_count()
    return min(max(0, rank + max(0, size-(mask & rect).bit_count()) - 4 - q)
               for rect, rank in RECTS
               if size-(mask & rect).bit_count() <= 4+q)

def prefix_rank(mask):
    return 4*(sum(bool(mask & (15 << (4*i))) for i in range(4)) +
              sum(bool(mask & (0x1111 << i)) for i in range(4)))

def all_cuts():
    envelope = [[100]*3 for _ in range(17)]
    for past in range(ALL):
        k = past.bit_count()+1
        suffix = ALL ^ past
        # Ignore earlier cheap final outputs, a relaxation.
        before = min(prefix_rank(past | (1 << i))
                     for i in range(16) if suffix >> i & 1)-4
        for q in range(3):
            envelope[k][q] = min(envelope[k][q], before+suffix_bounds(suffix,q))
    return envelope

def main():
    envelope = all_cuts()
    print("cut q=0 q=1 q=2")
    for k, bounds in enumerate(envelope[1:], 1):
        print(k, *bounds)
    floors = tuple(max(row[q] for row in envelope[1:]) for q in range(3))
    print("id n4 m4 q4 e4 allowance floor slack")
    for i, line in enumerate(Path(__file__).with_name("minimum_439.tsv").read_text().splitlines(), 1):
        _, _, _, n4, m4, q4, _, _, _, e4, *_ = map(int, line.split())
        allowance = 3*n4 + m4 - 56
        floor = floors[q4]
        print(i,n4,m4,q4,e4,allowance,floor,allowance-floor)

if __name__ == "__main__":
    main()
