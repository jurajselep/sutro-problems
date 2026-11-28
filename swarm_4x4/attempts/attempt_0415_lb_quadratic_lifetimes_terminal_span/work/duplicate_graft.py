"""Two distinct quadratic sink groups each admit three interchangeable paid sites."""
from pathlib import Path
from site_quotient import replay, cut_bound

original = Path("candidate/best_4x4.ir")
fixture = Path("work/duplicate_signatures.ir")
lines = original.read_text().splitlines()
graft = ["mul 1,1,3"]
for addr in (25,15):
    graft.extend(f"{op} {addr},{addr},40" for op in ("add", "add", "sub"))
    graft.append(f"sub {addr},{addr},1")
fixture.write_text("\n".join(lines[:5] + graft + lines[5:]) + "\n")
score, states, ops, outs = replay(fixture)
summary = cut_bound(states, ops, outs, 3, 25, True)
assert summary[2] < summary[6] == summary[5], summary
print(score, summary)
