"""Find cost-449 lifts using the same instructions for all address bands."""
import csv
import json
from collections import Counter
from itertools import product
from functools import lru_cache
from pathlib import Path

from ortools.sat.python import cp_model

HERE = Path(__file__).resolve().parent
ARCHIVE = next(HERE.parents[2].glob("attempts/attempt_0597_*/work/address_lifts.tsv"))
BANDS = ((1,), tuple(range(2, 5)), tuple(range(5, 10)), tuple(range(10, 17)),
         tuple(range(17, 26)), tuple(range(26, 36)))
KINDS = "NMQE"
WEIGHT = {a: i + 1 for i, band in enumerate(BANDS) for a in band}
NAMES = "c n0 n1 n4 m4 q4 t0 P q1 e4 r9 r16 r25 d".split()


def marginals(row):
    suffix = [(row["n0"], row["m0"], row["q0"], 16),
              (row["n1"], row["m1"], row["q1"], 15),
              (row["n4"], row["m4"], row["q4"], row["e4"])]
    suffix += [tuple(row[k + str(s)] for k in "nmqe") for s in (9, 16, 25)]
    suffix += [(0, 0, 0, 0)]
    return [tuple(a - b for a, b in zip(l, r))
            for l, r in zip(suffix, suffix[1:])]


def pairs(ports, count):
    """Take pairs of distinct addresses, preferring the largest piles."""
    remaining = Counter(ports)
    for _ in range(count):
        ((a, _), (b, _)) = remaining.most_common(2)
        for x in (a, b):
            remaining[x] -= 1
            if not remaining[x]:
                del remaining[x]
        yield a, b
    ports[:] = list(remaining.elements())


def instruction_table(addresses, row):
    ports = [[a["address"] for a in addresses for _ in range(a["reads"][k])]
             for k in range(4)]
    n, m, q, e = ports
    dest, = (a["address"] for a in addresses if a["pivot_dest"])
    other, = (a["address"] for a in addresses if a["pivot_source"] and not a["pivot_dest"])
    assert len(m) == 2 * row["P"]
    m.remove(dest)
    m.remove(other)
    result = [("pivot", dest, other)]
    result.extend(("mul", a, b) for a, b in pairs(m, len(m)//2))
    if row["d"] % 2:
        q.remove(1)
        i = next(i for i, a in enumerate(q) if a > 1)
        result.append(("cancel", 1, q.pop(i)))
    hi = [a for a in q if a > 1][:row["d"] - row["d"] % 2]
    assert len(hi) == row["d"] - row["d"] % 2
    for a in hi:
        q.remove(a)
    result.extend(("cancel", a, b) for a, b in zip(hi[::2], hi[1::2]))
    result.extend(("qadd", a, b) for a, b in pairs(q, 32))
    result.extend(("qcopy", a) for a in q)
    result.extend(("add", a, b) for a, b in pairs(n, row["D"] - 32))
    result.extend(("copy", a) for a in n)
    result.extend(("exit", a) for a in e)
    return result


def address_model(by_band, c):
    model = cp_model.CpModel()
    reads, touched, missed, source, dest = {}, {}, {}, {}, {}
    for band, counts in zip(BANDS, by_band):
        for a in band:
            for k, count in zip(KINDS, counts):
                reads[a,k] = model.new_int_var(0, min(1, count) if k == "E" else count, f"{a}{k}")
            touched[a] = model.new_bool_var(f"t{a}")
            missed[a] = model.new_bool_var(f"u{a}")
            source[a] = model.new_bool_var(f"s{a}")
            dest[a] = model.new_bool_var(f"d{a}")
            model.add(touched[a] + missed[a] <= 1)
            model.add(reads[a,"N"] >= touched[a])
            model.add(reads[a,"M"] >= 4*missed[a])
            model.add(reads[a,"M"] >= source[a])
            model.add(dest[a] <= source[a])
            model.add(reads[a,"Q"] >= dest[a])
            model.add(sum(reads[a,k] for k in KINDS) >= 1)
        for k, count in zip(KINDS, counts):
            model.add(sum(reads[a,k] for a in band) == count)
    model.add(sum(touched.values()) + sum(missed.values()) == 32)
    model.add(sum(missed.values()) == c)
    model.add(sum(source.values()) == 2)
    model.add(sum(dest.values()) == 1)
    # Addresses are interchangeable within a band. Fix the used high addresses
    # to 26..35; the unused eleventh slot in that band may be renamed.
    solver = cp_model.CpSolver()
    solver.parameters.num_search_workers = 1
    status = solver.solve(model)
    if status == cp_model.INFEASIBLE:
        return None
    assert status in (cp_model.OPTIMAL, cp_model.FEASIBLE)
    return [dict(address=a, reads=[solver.value(reads[a,k]) for k in KINDS],
                 original=int(solver.value(touched[a]) + 2*solver.value(missed[a])),
                 pivot_source=solver.value(source[a]), pivot_dest=solver.value(dest[a]))
            for a in WEIGHT]


def rows():
    with ARCHIVE.open() as src:
        for row in csv.DictReader(src, delimiter="\t"):
            yield {key: int(value) for key, value in row.items()}


def main():
    for row in rows():
        bands = marginals(row)
        addr = address_model(bands, row["c"])
        if addr is None:
            continue
        try:
            ins = instruction_table(addr, row)
        except ValueError:
            continue
        out = dict(row=row, bands=bands, addresses=addr, instructions=ins)
        (HERE/"witness.json").write_text(json.dumps(out, indent=2)+"\n")
        print("cost", sum((i+1)*sum(b) for i,b in enumerate(bands)), "bands", bands, "pivot", ins[0])
        return
    raise SystemExit("no witness")



@lru_cache(maxsize=None)
def band_options(size, ports, missed_bound, head_roles, allow_exit):
    n, m, q, e = ports
    if len(head_roles) > size or e > size or min(ports) < 0:
        return frozenset()
    options = set()
    for originals in product(range(3), repeat=len(head_roles)):
        # Head role 1 is the overwritten operand. Role 0 is the other operand.
        own_t = originals.count(1)
        own_u = originals.count(2)
        own_m = len(head_roles) - own_u
        need_q = int(1 in head_roles)
        if need_q > q + (e if allow_exit else 0):
            continue
        for u in range(own_u, min(missed_bound, (m-own_m)//4)+1):
            for t in range(own_t, min(n, size-u-originals.count(0))+1):
                used = t + 4*u + own_m + need_q
                covered = t + u + originals.count(0)
                if sum(ports)-used >= size-covered:
                    options.add((t+u,u))
    return frozenset(options)


def possible(counts, c, allow_exit=False):
    answers = set()
    for d, s in product(range(5), range(6)):
        if counts[d][2] + (counts[d][3] if allow_exit else 0) == 0:
            continue
        if counts[d][1] < 1 + int(d == s) or counts[s][1] < 1:
            continue
        frontier = {(0, 0)}
        for b, (band, ports) in enumerate(zip(BANDS, counts)):
            roles = ((1,) if b == d else ()) + ((0,) if b == s else ())
            st = band_options(len(band), ports, c, roles, allow_exit)
            frontier = {(i+j, u+v) for i,u in frontier for j,v in st if i+j <= 32 and u+v <= c}
            if not frontier:
                break
        if (32,c) in frontier:
            answers.add(d)
    return frozenset(answers)


def census():
    totals = Counter()
    distinct = {name: set() for name in ("q", "q_or_exit", "qdest17")}
    read_rows = {name: set() for name in distinct}
    cache = {}
    for row in rows():
        key = (tuple(marginals(row)), row["c"])
        if key not in cache:
            cache[key] = possible(*key), possible(*key, allow_exit=True)
        q, q_or_exit = cache[key]
        assert q <= q_or_exit
        for condition, name in [(bool(q), "q"), (bool(q_or_exit), "q_or_exit"), (4 in q, "qdest17")]:
            if condition:
                totals[name] += 1
                distinct[name].add(key)
                read_rows[name].add(tuple(row[key] for key in NAMES))
    print("full rows", dict(totals))
    print("marginals", {k: len(v) for k,v in distinct.items()})
    print("14-counter projections", {k: len(v) for k,v in read_rows.items()})


if __name__ == "__main__":
    import sys

    if sys.argv[1:] == ["--census"]:
        census()
    else:
        main()
