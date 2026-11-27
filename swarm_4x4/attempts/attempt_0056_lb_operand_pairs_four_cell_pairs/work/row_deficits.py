from collections import Counter
from pathlib import Path

def deficit(c, n1, m4, p, q1):
    return max(0, (528 + 5*c - 4*(n1 + m4 + q1) - 6*p + 3) // 4)

base = Path(__file__).parent
shared = Counter()
for line in (base / "rows.txt").read_text().splitlines()[:-1]:
    c, p, n4, m4, q4, t = map(int, line.split())
    n1, q1 = max(0, 31-c), max(32, (p+33)//2)
    shared[deficit(c, n1, m4, p, q1)] += 1

explicit = Counter()
for line in (base / "counts.txt").read_text().splitlines()[1:-1]:
    c, n0, n1, n4, m4, q4, t, p, q1, e4, r9 = map(int, line.split())
    explicit[deficit(c, n1, m4, p, q1)] += 1

print("additional charged reads -> rows")
print("shared", dict(sorted(shared.items())))
print("explicit", dict(sorted(explicit.items())))
