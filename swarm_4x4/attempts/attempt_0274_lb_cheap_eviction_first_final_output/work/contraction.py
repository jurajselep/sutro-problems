from collections import Counter
from pathlib import Path
from random import Random

def rank(vectors):
    basis = {}
    for value in vectors:
        while value:
            pivot = value.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = value
                break
            value ^= basis[pivot]
    return len(basis)

def matrix_rank(matrix):
    return rank((matrix >> (4 * i)) & 15 for i in range(4))

def columns(x, y):
    return [
        sum(((y >> (4*k+j)) & 1) << (4*i+k) for k in range(4))
        | sum(((x >> (4*i+k)) & 1) << (16+4*k+j) for k in range(4))
        for i in range(4) for j in range(4)
    ]

frequency = Counter(map(matrix_rank, range(1 << 16)))
rng = Random(274)
histogram = Counter()
for r, xr in frequency.items():
    for s, ys in frequency.items():
        x = sum(1 << (5*i) for i in range(r))
        y = sum(1 << (5*i) for i in range(s))
        expected = 4*(r+s)-r*s
        assert rank(columns(x, y)) == expected
        histogram[expected] += xr*ys
examples = {r: [x for x in range(1 << 16) if matrix_rank(x) == r] for r in frequency}
for r, xs in examples.items():
    for s, ys in examples.items():
        for _ in range(256):
            assert rank(columns(rng.choice(xs), rng.choice(ys))) == 4*(r+s)-r*s

# A[0,0] and B[0,0..3] are at addresses 1..5.
# Three prefix products are stored at 33..35. The fourth overwrites address 1.
# Other coordinates are placed in the remaining addresses 6..32.
contracted = columns(1, 0)
before = [1 << i for i in range(32)]
before += [contracted[j] << 32 for j in range(3)]
seed = contracted[3] << 32
assert rank(before) == 35 and rank(before + [seed]) == 36
assert rank(before[1:] + [seed]) == 35
assert rank(con for con in contracted) == 4
assert all(not c or c in contracted[:4] for c in contracted)
rows_path = (Path(__file__).resolve().parents[2]
             / 'attempt_0261_lb_cheap_eviction_first_final_output/work/selected448.txt')
rows = [tuple(map(int, line.split())) for line in rows_path.read_text().splitlines()]
# At the abstract boundary, each of the 35 addresses must be read once.
# The extra read of the pivot's new version at address 1 is below all thresholds.
first_reads = range(1, 36)
thresholds = (4, 9, 16, 25)
required = tuple(sum(address > threshold for address in first_reads)
                 for threshold in thresholds)
fits = 0
for row in rows:
    _, _, _, n4, m4, q4, _, _, _, e4, r9, r16, r25, _ = row
    available = (n4 + m4 + q4 + e4, r9, r16, r25)
    fits += all(have >= need for have, need in zip(available, required, strict=True))
assert len(rows) == 21
print('matrix rank histogram:', dict(sorted(frequency.items())))
print('separator contraction rank histogram:', dict(sorted(histogram.items())))
print('checks: 25 canonical pairs, 6400 sampled pairs, zero mismatches')
print('nonzero separators fitting rank <= 4:', sum(n for r, n in histogram.items() if 0 < r <= 4))
print('minimum mixed rank:', min(4*(r+s)-r*s for r in range(1,5) for s in range(1,5)))
print('minimum cumulative reads at 4, 9, 16, 25:', required)
print(f'rows fitting abstract boundary witness: {fits}/{len(rows)}')
