"""Match all cuts by projected counter row and physical graph profile."""
from collections import Counter
from pathlib import Path
import re
from z3 import And, Bool, Implies, Int, Or, Solver, sat, unsat

work = Path(__file__).resolve().parent
attempts = work.parent.parent
raw = {tuple(map(int, line.split())) for line in (work / "rows448.txt").read_text().splitlines()}
archive = next(attempts.glob("attempt_0237_*/work/frontier448.txt"))
rows = []
for line in archive.read_text().splitlines():
    head, tail = line.split("|")
    idx, directions, *_ = map(int, head.split())
    row = tuple(map(int, tail.split()))
    assert row in raw
    rows.append((idx, directions, row))
source = next(attempts.glob("attempt_0203_*/candidate/lean/Matmul4x4/Proofs/Cap448Profiles.lean"))
table = source.read_text().split("def possibilities : List Profile := [", 1)[1].split("]", 1)[0]
profiles = [tuple(map(int, re.findall(r"\d+", line))) for line in table.splitlines() if "(" in line]

observed, demand, redundant = [Bool(name) for name in ("observed", "lastDemand", "redundant")]
rank_majors, nullity = Int("rankMajors"), Int("summedNullity")
failures, clean, mixed = Int("failures"), Int("clean"), Int("mixed")
square, full_outside_near = Bool("square"), Bool("fullOutsideNear")
dark = Int("dark")

def scan(label, *, lifetime=False, graph=False, force=False, hall=False, square_test=False):
    surviving_rows, surviving_profiles = set(), set()
    rank_cases = Counter()
    for idx, directions, row in rows:
        frequent, n0, _, _, m4, _, _, products, _, _, _, _, r25, cancel = row
        for profile in profiles:
            p, c, d, branch, zeros, support_major, near = profile
            if (p, c, d) != (products, frequent, directions):
                continue
            spent = 480 + 2 * support_major + near + 2 * branch + c + 8 * zeros
            tight = spent == 4 * d + 8 * p
            nonleaf = 2 * p - d - branch
            leaf = d - nonleaf
            old_discount = c * max(0, near - 1) if tight else 0
            star_capacity = min(2 * near, near + 1, 6)
            # In the tight visibility case every frequent star has four
            # independent tags. At least c stars satisfy that condition.
            new_discount = c * (2 * near - star_capacity) if tight else 0
            solver = Solver()
            active_cap = 4 * d + 8 * p - 2 * branch - c - 8 * zeros
            solver.add(rank_majors >= 0, rank_majors <= support_major,
                       480 + 2 * rank_majors + nullity <= active_cap,
                       dark >= 0, dark <= 15,
                       full_outside_near == (nullity == near),
                       nullity >= near, failures >= max(0, leaf - zeros) * max(0, 2 - support_major),
                       failures <= (2 + branch) * near - old_discount,
                       Implies(demand, observed))
            if support_major == 2:
                solver.add(224 <= 7 * nonleaf + 4 * failures)
            if support_major == 3:
                solver.add(32 <= nonleaf + failures)
            if lifetime:
                solver.add(Implies(And(observed, redundant), r25 >= 11))
            if graph:
                solver.add(failures <= (2 + branch) * near - new_discount,
                           Implies(And(square, full_outside_near), 3 <= dark + near))
                # The scalar budget is kernel-checked. The program-to-
                # component extraction remains a scoped mathematical claim.
                if (p, d, c) == (40, 44, 2):
                    solver.add(rank_majors <= 2)
            if hall:
                supply = 4 + m4 + n0
                solver.add(2 * clean <= branch, clean >= 0, mixed >= 0,
                           spent - c + clean <= 4 * d + 8 * p,
                           480 + 5 * clean <= 4 * d + 8 * p,
                           Or(And(p >= 39, 4 * p >= 152 + 3 * clean + (clean + 3) / 4),
                              485 + 5 * clean <= 4 * d + 8 * p),
                           32 + 2 * d + mixed <= clean + 2 * (supply + cancel),
                           Or(mixed > 0, 32 + 2 * d <= clean + 2 * supply))
            if force:
                solver.add(demand, redundant)
            if square_test:
                solver.add(square, dark <= 2)
            for rank in range(support_major + 1):
                result = solver.check(rank_majors == rank)
                assert result in (sat, unsat)
                if result == sat:
                    surviving_rows.add(idx)
                    surviving_profiles.add((idx, profile))
                    rank_cases[idx, profile, rank] += 1
    print(label, "rows", len(surviving_rows), "row/profile pairs", len(surviving_profiles),
          "rank splits", len(rank_cases))
    return surviving_rows, surviving_profiles, set(rank_cases)

print("raw", len(raw), "screened", len(rows))
base = scan("archive")
scan("lifetime", lifetime=True)
joined = scan("lifetime + graph", lifetime=True, graph=True)
for key in sorted(base[1] - joined[1]):
    print("removed row/profile", key)
for key in sorted(base[2] - joined[2]):
    print("removed rank split", key)
h = scan("joined + earlier Hall", lifetime=True, graph=True, hall=True)
if h[2]:
    print("remaining example", sorted(h[2])[0])
scan("joined + forced redundant demanded port", lifetime=True, graph=True, force=True)
scan("joined + square with at most two dark selectors", lifetime=True, graph=True, square_test=True)

raw_447 = {tuple(map(int, line.split())) for line in (work / "rows447.txt").read_text().splitlines()}
extra_read = {row[:12] + (row[12] - 1,) + row[13:] for row in raw if row[12] >= 11}
assert extra_read == raw_447
print("extra read: cap-448 normalized rows match cap-447 rows", len(extra_read))
