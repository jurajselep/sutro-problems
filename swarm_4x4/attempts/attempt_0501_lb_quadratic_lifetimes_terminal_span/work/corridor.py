"""Couple read occurrences at the two pure-rank losses and follow one coefficient."""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path
import sys

sys.dont_write_bytecode = True
WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parent.parent
sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0159_*/work"))))
from trace_ports import build, insert


def rank(values):
    pivots = {}
    for value in values:
        insert(pivots, value)
    return len(pivots)


def analyze(path, homes, discard, origin=1):
    score, states, args, kinds, _, quad, outputs, linear = build(path, with_linear=True)
    first_line, *_, exit_line = path.read_text().splitlines()
    inputs = first_line.split(",")
    i, j = sorted(inputs.index(str(a)) for a in homes)
    bit = 1 << (32*i+j)
    terminal, = [v for v in outputs if quad[v] & bit]
    assert quad[origin] == bit and origin not in states[discard].values()
    end = len(states)
    events = [(t, s, a, v) for t, reads in args.items()
              for s, (v, a) in enumerate(reads)]
    events += [(end, s, int(a), v) for s, (v, a) in
               enumerate(zip(outputs, exit_line.split(",")))]
    by_version = defaultdict(list)
    for e in events:
        by_version[e[3]].append(e)
    suffix = set()
    pure_rank = [0]*len(states)
    for t in reversed(args):
        suffix.update(linear[v] for v, _ in args[t] if not quad[v])
        pure_rank[t-1] = rank(suffix)
    first = max(c for c, r in enumerate(pure_rank) if r == 32)
    second = max(c for c, r in enumerate(pure_rank) if r == 31)
    pending, used = {terminal}, {end}
    for t in reversed(args):
        if t <= discard:
            break
        if t in pending and kinds[t] != "mul":
            pending.remove(t)
            used.add(t)
            for v, _ in args[t]:
                pending.symmetric_difference_update([v])
    retained = sorted(v for v in pending if v <= discard and quad[v] & bit)
    fresh = sorted(v for v in pending if v > discard and quad[v] & bit)
    assert (len(retained)+len(fresh)) % 2 == 1
    assert all(kinds[v] == "mul" for v in fresh)
    retention = len(retained) % 2 == 1
    witness = (retained if retention else fresh)[0]
    charge = next(e for e in by_version[witness] if e[0] > discard and e[0] in used)
    producer = [] if retention else [e for e in events if e[0] == witness]
    # One representative per version at each cut. A common read is global,
    # including its instruction/exit and source slot.
    def ports(c):
        return {next(e for e in by_version[v] if e[0] > c)
                for v in states[c].values() if any(e[0] > c for e in by_version[v])}
    one, two = ports(first), ports(second)
    observed = sum(e[2] > 25 for e in events)
    # Inclusion-exclusion over actual high occurrence sets. Both cuts need
    # their own high representatives, but a shared occurrence is counted once.
    def floor(a, b, threshold, extra=()):
        a_hi = {e for e in a if e[2] > threshold}
        b_hi = {e for e in b if e[2] > threshold}
        return (max(0, len(a)-threshold) + max(0, len(b)-threshold)
                - min(max(0, len(a)-threshold), max(0, len(b)-threshold),
                      len(a_hi & b_hi))
                + sum(e[2] > threshold and e not in a | b for e in extra))
    charge_set = {charge, *producer}
    stand = {s: max(floor(one, one, s, charge_set), floor(two, two, s, charge_set))
             for s in (16,25)}
    paired = {s: max(stand[s], floor(one, two, s, charge_set)) for s in (16,25)}
    assert paired[25] <= observed
    survivors = lambda f: sum(r[11] >= f[16] and r[12] >= f[25] for r in ROWS)
    ancestry = []
    for c in (discard, first, second):
        ancestry.append([(v, a, quad[v].bit_count()) for a, v in states[c].items()
                         if quad[v] & bit and any(e[0] > c for e in by_version[v])])
    print(f"{path.stem}: {score} {'retention' if retention else 'recomputation'} "
          f"cut={discard}/{first}/{second} width={len(one)}/{len(two)} "
          f"sharedHi={sum(e[2]>25 for e in one & two)} observed={observed} "
          f"charge={sorted(charge_set)} active={ancestry} "
          f"standalone={stand} paired={paired} survivors={survivors(stand)}->{survivors(paired)}",
          flush=True)
    return retention, paired


row_file = next(ATTEMPTS.glob("attempt_0250_*/work/minimum-rows.log"))
raw_rows = row_file.read_text().splitlines()[4:]
ROWS = [tuple(map(int, line.split())) for line in raw_rows]
assert len(ROWS) == 21 and all(row[11:13] == (20, 10) for row in ROWS)


if __name__ == "__main__":
    print("rows", len(ROWS), sha256(("\n".join(raw_rows)+"\n").encode()).hexdigest())
    controls = next(ATTEMPTS.glob("attempt_0441_*/work"))
    for name, homes, cut in [
        ("retained_packed", (8, 26), 4),
        ("recomputed_packed", (8, 26), 2),
        ("retained_unpacked", (8, 26), 3),
        ("recomputed_unpacked", (8, 26), 2),
    ]:
        analyze(controls / (name+".ir"), homes, cut)
