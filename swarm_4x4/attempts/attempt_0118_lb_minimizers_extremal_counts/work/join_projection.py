"""Integer relaxation of the two cuts on the same full read stream."""
from itertools import product
import os
from collections import Counter
from pathlib import Path
from subprocess import check_output

root = Path(__file__).resolve().parents[3]
scan = root / "scripts/extremal-scan"
# Let the wrapper build a private copy if the shared source hash changes.
scan_env = {**os.environ, "XDG_CACHE_HOME": str(Path(__file__).resolve().parent / "cache")}

def rows(cap):
    raw = check_output([scan, "joint-reserve", "cases", str(cap), "--rank-loss"], text=True, env=scan_env)
    return [tuple(map(int, line.split())) for line in raw.splitlines()]

def tier_options(row, threshold, reads, minimum_nonmul):
    c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, d = row
    for n in range(max(minimum_nonmul, 32-threshold-c), min(reads, n4)+1):
        for m in range(min(reads-n, m4)+1):
            for q in range(min(reads-n-m, q4)+1):
                e = reads-n-m-q
                if e > e4 or (threshold == 16 and q+e < 1):
                    continue
                cheap = m+threshold
                if 544+5*c > 2*(t0+cheap)+4*p:
                    continue
                if 546+5*c > 2*(t0+cheap)+4*p and 416+5*c > 2*(n0+cheap)+8*p:
                    continue
                if 672+3*c > 2*(t0+n0)+4*cheap+4*p:
                    continue
                if 200 > t0+cheap:
                    continue
                if 480+5*c > 4*(cheap+n1+d)+8*p:
                    continue
                if 272 > 2*(cheap+n0+d)+4*p:
                    continue
                yield n, m, q, e

def equality_models(row):
    c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, d = row
    assert (r16, r25) == (20, 10)
    # The late input-arrival cut saturates both terms of the tier-16 proof.
    # Thus all 16 cheap initial addresses are used and its high prefix reads
    # consist precisely of first reads of distinct original addresses.
    # At the earlier rank-loss cut, 35 distinct live addresses require at
    # least 19 distinct suffix addresses above 16, and 10 above 25.
    for unread, early16, unread25, high_orig, repeat in product(
        (1, 2), (0, 1), range(3), range(7, 11), range(2)
    ):
        late16 = 16 - unread
        if unread25 > unread:
            continue
        late25 = high_orig - unread25
        if not 0 <= late25 <= late16 - early16:
            continue
        # At most one tier-16 repeat, and none above 25. An early read
        # can itself account for the repeat if the address is read again.
        # Each sole read is an instruction read, and is non-multiplicative.
        # OneShotPair gives a separate gate for each. The floor counts only
        # those source occurrences, not a second source for COPY.
        solos = 16 - repeat
        if solos > n4:
            continue
        # Include the existing common baseline Hall test, with the
        # sixteen-cell resident-cut floor providing one quadratic/exit read.
        if 274 > 2*(r16 + c+n0+d) + 4*p:
            continue
        for tier16, tier25 in product(tier_options(row, 16, r16, 16),
                                       tier_options(row, 25, r25, high_orig)):
            if any(a < b for a, b in zip(tier16, tier25)):
                continue
            yield (unread, early16, late16, late25, high_orig, repeat, solos, tier16, tier25)

def placement_witness(high_orig, unread, unread25):
    # Indexing is A row-major then B row-major. Use a separator z = e_A[0,0].
    # Attempt 113 forces z to vanish on every untouched high unit and its
    # matched opposite-side units. Put A[0,0] and B[0,j] below both thresholds.
    cheap = {0, 16, 17, 18, 19}
    cheap.update(i for i in range(32) if i not in cheap and len(cheap) < 16)
    expensive = sorted(set(range(32)) - cheap)
    high25 = expensive[:high_orig]
    middle = expensive[high_orig:]
    tail = high25[:unread25] + middle[:unread-unread25]
    assert len(tail) == unread
    for u in expensive:
        assert u != 0
        for partner in (
            [16 + 4*(u % 4) + j for j in range(4)] if u < 16
            else [4*i + (u-16)//4 for i in range(4)]
        ):
            assert partner != 0
    return sorted(cheap), high25, tail

frontier = rows(443)
counts = Counter()
no_high_exits = {}
for row in frontier:
    for witness in equality_models(row):
        unread, _, _, late25, high_orig, *_ = witness
        placement_witness(high_orig, unread, high_orig-late25)
        counts[row] += 1
        if witness[-2][3] == 0:
            no_high_exits.setdefault(row, witness)
print(f"cap 443 frozen rows: {len(frontier)}")
print(f"cut and one-shot constraints: {len(counts)} rows, {sum(counts.values())} integer extensions")
print("rows with an extension using no exits above 16:", len(no_high_exits))
print("first surviving row:", next(iter(no_high_exits)))
print("extension (unread, early16, late16, late25, high_orig, repeat, solos, tier16 class counts, tier25 class counts):",
      next(iter(no_high_exits.values())))
print("compatible original placement (<=16 indices, >25 indices, unread at late cut):",
      placement_witness(7, 1, 0))
print(f"cap 442 frozen rows: {len(rows(442))}")
print(f"cap 444 rows with R25>=11: {sum(row[12] >= 11 for row in rows(444))}")
