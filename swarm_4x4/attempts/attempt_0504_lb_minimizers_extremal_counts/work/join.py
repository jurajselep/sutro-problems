"""Join proved endpoint and arrival constraints on the same physical counters."""
import json
import re
import runpy
from collections import Counter
from pathlib import Path
from z3 import And, If, Ints, Optimize, Or, Solver, sat, unsat

work = Path(__file__).resolve().parent
attempts = work.parents[1]
prior = runpy.run_path(str(next(attempts.glob("attempt_0439_*/work/peer_arithmetic.py"))))
globals().update({key: prior[key] for key in ("vs", "c", "n0", "n1", "n4", "m", "q",
                                              "t", "p", "q1", "e", "r", "d", "H", "g", "D")})
profile_src = next(attempts.glob("attempt_0203_*/candidate/lean/Matmul4x4/Proofs/Cap448Profiles.lean"))
profiles = [tuple(map(int, re.findall(r"\d+", line)))
            for line in profile_src.read_text().split("def possibilities : List Profile := [", 1)[1].split("]", 1)[0].splitlines()
            if "(" in line]
assert len(profiles) == 45
clean, mixed, r16, r25 = Ints("clean mixed r16 r25")
supply = 4 + m + n0
base = [v >= 0 for v in (*vs, clean, mixed, r16, r25)]
base += [expr for key, expr in prior["constraints"].items() if key not in {"new", "overlap", "hcap"}]
base += [r16 >= 20, r25 == 10, n1+n4+m+q+t+p+q1+e+r+r16+r25 <= 417]
base += [Or(q >= 3, 96 <= 3*n4+m+q+2*If(q>=1,q-1,0))]
base += [480+5*clean <= 4*D+8*p,
         Or(And(p >= 39, 4*p >= 152+3*clean+(clean+3)/4), 485+5*clean <= 4*D+8*p)]
raw = 32+2*D+mixed <= clean+2*(supply+d)
# For mixed >= 4, drop the mask bound. This weakens it, while small mixed
# counts retain their exact exponential bound without nonlinear solver terms.
mask = [Or(mixed != k, 32+2*D+mixed <= clean+2*(supply+2**k-1)) for k in range(4)]
prior_raw = Or(mixed > 0, 32+2*D <= clean+2*supply)
survivors = {}
deficit = 6*(32+D) - (6*(supply+d)+2*clean+2*p)
deficits = {}
for label, extra in [("endpoint", []), ("raw", [raw, prior_raw]),
                     ("masked", [raw, *mask]), ("two-major", [raw, *mask]),
                     ("conditional component", [raw, *mask,
                      6*(32+D) <= 6*(supply+d)+2*clean+2*p])]:
    witnesses = []
    for prof in profiles:
        P, C, V, B, Z, M, N = prof
        if label in ("two-major", "conditional component") and M == 2:
            nonleaves = 2*P-V-B
            if 224+C > 6*nonleaves+B+4*(2+B)*N:
                continue
        solver = Solver()
        solver.add(*base, *extra, p==P, c==C, D==V, 2*c<=B,
                   480+2*M+N+2*B+c+8*Z<=4*D+8*p)
        result = solver.check()
        assert result in (sat, unsat), result
        if result == sat:
            model = solver.model()
            witnesses.append(dict(profile=prof, counters={str(v): model.eval(v).as_long()
                              for v in (*vs, clean, mixed, r16, r25)}))
            if label == "two-major" and (P, C, V) not in deficits:
                optimum = Optimize()
                optimum.add(*solver.assertions())
                bound = optimum.minimize(deficit)
                assert optimum.check() == sat
                deficits[P, C, V] = bound.value().as_long()
    survivors[label] = witnesses
    print(label, len(witnesses), Counter(tuple(w["profile"][:3]) for w in witnesses), flush=True)
print("minimum conditional component deficit by family", deficits)
(work / "join.json").write_text(json.dumps(survivors, indent=2) + "\n")
