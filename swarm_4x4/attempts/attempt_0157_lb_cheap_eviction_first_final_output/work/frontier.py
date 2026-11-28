from collections import Counter
from pathlib import Path
from subprocess import check_output

script = Path(__file__).resolve().parents[3] / "scripts/extremal-scan"
binary = check_output([script, "--print-binary", "joint-reserve"], text=True).strip()

def read_rows(cap):
    output = check_output(
        [binary, "joint-reserve", "cases", str(cap), "--rank-loss"], text=True
    )
    for line in output.splitlines():
        row = tuple(map(int, line.split()))
        c, n0, n1, n4, m4, q4, t0, products, q1, e4, r9, r16, r25, reserve = row
        incidence = 120 + c + (c + 3) // 4
        combined = n0 + m4 + 36 + 2 * reserve + 4 * products
        hall = c + 2 * (4 + m4 + n0 + reserve) + 4 * products
        paired = 4 + m4 + n1 + reserve + 2 * products
        if combined < 2 * incidence or hall < 32 + 2 * incidence:
            continue
        if products < 40 and (combined < 242 or paired < 121):
            continue
        yield row

for cap in (443, 444, 445, 446):
    rows = list(read_rows(cap))
    retained = [row for row in rows if row[5] != 3 or row[3] + row[4] >= 36]
    print(cap, len(rows), len(retained), sorted(Counter(row[5] for row in rows).items()))
