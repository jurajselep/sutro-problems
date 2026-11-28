from collections import Counter
from pathlib import Path

def survivors(path):
    rows = [tuple(map(int, line.split())) for line in Path(path).read_text().splitlines()]
    remaining = []
    for row in rows:
        c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, d = row
        covers = [(n0+m4+36+2*d)//2, (n0+r9+c+10+2*d)//2,
                  4+m4+n1+d, r9+c+n1+d-22]
        if p >= 40 or min(covers) + 2*p >= 121:
            remaining.append(row)
    print(path, len(rows), '->', len(remaining), Counter((r[0], r[7]) for r in remaining))

survivors('work/base443.txt')
survivors('work/rounded443.txt')

# Exactly the four-cell cuts used by the Lean integration.
joined = []
for row in [tuple(map(int, line.split())) for line in Path('work/base443.txt').read_text().splitlines()]:
    c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, d = row
    incidence = 120 + c + (c + 3)//4
    combined = n0 + m4 + 36 + 2*d + 4*p
    hall = c + 2*(4 + m4 + n0 + d) + 4*p
    paired = 4 + m4 + n1 + d + 2*p
    if combined >= 2*incidence and hall >= 32 + 2*incidence:
        if p >= 40 or (combined >= 242 and paired >= 121):
            joined.append(row)
print('Exact Lean four-cell conjunction:', len(joined), 'survivors')
assert not joined
