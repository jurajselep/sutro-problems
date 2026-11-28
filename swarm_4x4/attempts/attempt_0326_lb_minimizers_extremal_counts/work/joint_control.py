"""Put the two read witnesses on one versioned IR and one cut."""
from pathlib import Path
import sys

work = Path(__file__).resolve().parent
attempts = work.parents[1]
sys.path.insert(0, str(next(attempts.glob("attempt_0159*/work"))))
from trace_ports import build, rank_mod

parent = next(attempts.glob("attempt_0311*/work/matched_retention_60.ir"))
header, *ops = parent.read_text().splitlines()
path = work / "retained_origin_and_linear_recovery.ir"
path.write_text("\n".join([header, "copy 63,1", *ops[:5], "copy 1,63", *ops[5:]]) + "\n")
score, states, args, kinds, dst, quad, outs, linear = build(path, with_linear=True)
birth, cut = 2, 7
old, target, threshold = 60, 1, 25
origin = states[birth][old]
coefficient = quad[origin]
assert coefficient and linear[origin] == 0
assert [a for a, v in states[birth].items() if quad[v] & coefficient] == [old]
assert origin not in states[cut].values()
assert not any(quad[t] & coefficient for t in range(birth + 1, cut + 1) if kinds[t] == "mul")

events = [(t, slot, a, v) for t, ports in args.items() for slot, (v, a) in enumerate(ports)]
events += [(len(args) + 1, slot, dst[v], v) for slot, v in enumerate(outs)]
out, = [v for v in outs if quad[v] & coefficient]
pending = {out}
for t in range(len(args), cut, -1):
    if t in pending and kinds[t] != "mul":
        pending.remove(t)
        for v, _ in args[t]:
            pending.symmetric_difference_update([v])
assert sum(v <= cut and bool(quad[v] & coefficient) for v in pending) % 2 == 1

demand = {target}
for t in range(cut, birth, -1):
    if dst[t] in demand:
        demand.remove(dst[t])
        if kinds[t] != "mul":
            demand.update(a for _, a in args[t])
assert demand == {63}
cheap = [linear[states[birth][a]] for a in demand if a <= threshold]
rank = rank_mod(cheap, [linear[states[cut][target]]])
assert rank == 1
relay_port = next(e for e in events if birth < e[0] <= cut and e[2:] == (old, origin))
recovery_port = next(e for e in events if birth < e[0] <= cut and e[2:] == (63, states[birth][63]))
assert relay_port != recovery_port
live = {v for t, _, a, v in events if t > cut and states[cut].get(a) == v}
assert len(live) == 35
distinct_live_high = {a for t, _, a, v in events
                      if t > cut and a > threshold and states[cut].get(a) == v}
new_high = [e for e in events if e[0] > cut and e[2] > threshold and e[3] > cut]
early_high = [e for e in events if e[0] <= birth and e[2] > threshold]
total_high = sum(a > threshold for _, _, a, _ in events)
joint_floor = len(early_high) + rank + 1 + len(distinct_live_high) + len(new_high)
assert joint_floor <= total_high
print(f"score={score} width={len(live)} birth={birth} cut={cut} rank={rank}")
print(f"relay_port={relay_port} recovery_port={recovery_port}")
print(f"R25 joined floor={joint_floor}, actual={total_high}")
