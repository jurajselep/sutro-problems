"""Join physical profiles, exact ADD/SUB reserves and suffix charges."""
import json
import pathlib
import runpy
from itertools import product
from z3 import And, If, Int, Or, Solver, sat
work = pathlib.Path(__file__).resolve().parent
attempts = work.parents[1]
prior = runpy.run_path(str(next(attempts.glob("attempt_0439_*/work/peer_arithmetic.py"))))
globals().update({k: prior[k] for k in ("vs", "c", "n0", "n1", "n4", "m", "q", "t", "p", "q1", "e", "r", "d", "H", "g", "D")})
A, clean, mixed, r16, r25 = map(Int, ["pure_add_slots", "clean", "mixed", "r16", "r25"])
supply = 4 + m + n0
base = [v >= 0 for v in (*vs, A, clean, mixed, r16, r25)]
base += [expr for key, expr in prior["constraints"].items() if key not in {"new", "overlap", "hcap"}]
base += [
    r16 >= 20, r25 >= 10, r25 == 10,
    n1+n4+m+q+t+p+q1+e+r+r16+r25 <= 417,
    Or(q >= 3, 96 <= 3*n4+m+q+2*If(q>=1,q-1,0)),
    32 <= clean + A,
    A <= n0,
    (A+mixed) % 2 == 0,
    480+5*clean <= 4*D+8*p,
    Or(And(p >= 39, 4*p >= 152+3*clean+(clean+3)/4), 485+5*clean <= 4*D+8*p),
    2*D+A+mixed <= 2*(supply+d),
]
# Using the proved finite inequalities for each feasible small mixed count.
base += [Or(mixed != k, 2*D+A+mixed <= 2*(supply+2**k-1)) for k in range(8)]
profiles = [(37,0,48,0,0,4,0), (38,0,46,0,0,3,1),
            (38,0,46,0,0,3,2), (38,0,46,0,0,4,0)]
results = {}
for P,C,V in sorted({q[:3] for q in profiles}):
    s = Solver()
    s.add(*base, p == P, c == C, D == V)
    arg = (A, clean, mixed, supply, d)
    assignments = []
    while s.check() == sat:
        mdl = s.model()
        values = tuple(mdl.eval(v).as_long() for v in arg)
        assignments.append(values)
        s.add(Or(*(v != val for v, val in zip(arg, values))))
    results[str((P,C,V))] = sorted(assignments)
    print((P,C,V), sorted(assignments))
# An asserted observer or additional lifetime charge would need a read
# outside the ten. Two middle-tier slots need at least 21 reads above 16.
for label, extra in [
        ("free", []),
        ("exclusive_pivot", [r25 >= 11]),
        ("high_corridor", [r25 >= 11]),
        ("two_middle_slots", [r16 >= 21]),
        ("component_ledger", [6*(32+D) <= 6*(supply+d)+2*clean+2*p])]:
    kept = []
    for prof in profiles:
        s = Solver()
        s.add(*base, p == prof[0], c == prof[1], D == prof[2], *extra)
        if s.check() == sat:
            kept.append(prof)
    results[label] = kept
    print(label, len(kept), kept)
(work / "joint_probe.json").write_text(json.dumps(results, indent=2) + "\n")
