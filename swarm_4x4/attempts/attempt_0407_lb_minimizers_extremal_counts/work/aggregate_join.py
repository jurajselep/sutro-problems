"""Check the archived cap-448 projection with common Hall and leaf counts."""
import re
from pathlib import Path
from z3 import Implies, Ints, Or, Solver, sat, unsat

ATTEMPTS = Path(__file__).resolve().parents[2]


def peer(n, relative):
    return next(ATTEMPTS.glob(f"attempt_{n:04d}_*")) / relative


def check(counters, profile, leaf_charge, nonisolated):
    p, c, distinct, branch, zero, major, near = profile
    _, n0, _, _, m4, _, _, _, _, _, r9, _, _, cancels = counters
    clean, mixed, m9, nonleaf, extra, nullity, spare, selected_branch, leaves, missing = Ints(
        "clean mixed m9 nonleaf extra nullity spare selected_branch leaves missing")
    s = Solver()
    s.add(clean >= 0, mixed >= 0, m9 >= 0, m9 <= m4, 31+m9 <= c+r9)
    s.add(480+5*clean <= 4*distinct+8*p)
    s.add(Implies(Or(p <= 38, 4*p < 152+3*clean+(clean+3)/4),
                  485+5*clean <= 4*distinct+8*p))
    for supply in (4+m4+n0, 9+m9+n0):
        s.add(32+2*distinct+mixed <= clean+2*(supply+cancels))
        s.add(Implies(mixed == 0, 32+2*distinct <= clean+2*supply))
    if leaf_charge:
        s.add(*(x >= 0 for x in (nonleaf, extra, nullity, spare, selected_branch, leaves, missing)))
        s.add(nonleaf+branch+distinct == 2*p)
        s.add(nullity+2*extra+2*branch+8*zero+spare+480 == 4*distinct+8*p)
        s.add(distinct <= nonleaf+zero+2*leaves, 4*leaves <= 6*extra+2*missing)
        s.add(missing <= 2*nullity+selected_branch, selected_branch <= 4*branch+2*spare)
        s.add(Implies(distinct == nonleaf+zero+2*leaves, missing == 0))
        # 'Major' counts raw active endpoint populations >=34. Each near
        # character has exactly 33 active endpoints and hence rank 32.
        s.add(nullity >= near, nullity+2*extra >= 2*major+near)
        if nonisolated and (p, c, distinct) == (38, 1, 47):
            s.add(missing <= (major+near)*(nonleaf+zero+2*leaves-distinct))
    status = s.check()
    assert status in (sat, unsat)
    if status == unsat:
        return None
    m = s.model()
    return {str(k): m[k].as_long() for k in m}


def main():
    source = peer(203, "candidate/lean/Matmul4x4/Proofs/Cap448Profiles.lean").read_text()
    table = source.split("def possibilities : List Profile := [")[1].split("]")[0]
    profiles = [tuple(map(int, match)) for match in re.findall(r"\((\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+)\)", table)]
    assert len(profiles) == 45
    data = peer(237, "work/frontier448.txt").read_text().splitlines()
    for leaf_charge, nonisolated in ((False, False), (True, False), (True, True)):
        retained = []
        for line in data:
            head, body = line.split("|")
            index, d, *_ = map(int, head.split())
            counters = tuple(map(int, body.split()))
            p, c = counters[7], counters[0]
            witnesses = []
            for profile in profiles:
                if profile[:3] != (p, c, d) or (p,c,d,profile[5]) == (40,2,44,0):
                    continue
                model = check(counters, profile, leaf_charge, nonisolated)
                if model is not None:
                    witnesses.append((profile, model))
            if witnesses:
                retained.append((index, len(witnesses)))
                if leaf_charge:
                    print("witness", index, witnesses[0])
        print("leaf charge:", leaf_charge, "nonisolated:", nonisolated, "rows:", retained,
              "pairs:", sum(count for _, count in retained))


if __name__ == "__main__":
    main()
