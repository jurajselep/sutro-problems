"""Compare physical retention and recomputation on one cap-448 row set."""
from hashlib import sha256
from math import isqrt
from pathlib import Path
import sys

sys.dont_write_bytecode = True
WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parent.parent
sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0159_*/work"))))
from trace_ports import build, rank_mod

header, *ops = (WORK.parent / "candidate/best_4x4.ir").read_text().splitlines()
rows_path = next(ATTEMPTS.glob("attempt_0250_*/work/minimum-rows.log"))
rows = [tuple(map(int, line.split())) for line in rows_path.read_text().splitlines()[4:]]
assert len(rows) == 21 and all(r[11:13] == (20, 10) for r in rows)
row_bytes = "".join(" ".join(map(str, r)) + "\n" for r in rows).encode()
print("rows", len(rows), "sha256", sha256(row_bytes).hexdigest())

def write(name, instructions):
    path = WORK / f"{name}.ir"
    path.write_text("\n".join([header, *instructions]) + "\n")
    return path

def trace(name, instructions):
    path = write(name, instructions)
    return build(path, with_linear=True)

homes = list(map(int, header.split(",")))
i, j = sorted(homes.index(a) for a in (1, 2))
bit = 1 << (32 * i + j)
assert ops[:6] == ["mul 40,1,3", "mul 25,1,2", "mul 15,1,7", "mul 16,1,4",
                   "copy 1,5", "mul 41,1,3"]

def audit(name, instructions, origin, cut, expected, rewrite=None):
    cost, states, args, kinds, dst, quad, outs, linear = trace(name, instructions)
    scratch = dst[origin]
    assert quad[origin] == bit
    assert [v for v in states[origin].values() if quad[v] & bit] == [origin]
    assert states[cut][scratch] != origin
    out, = [v for v in outs if quad[v] & bit]

    def origins(boundary):
        pending = {out}
        for v in reversed(args):
            if v > boundary and v in pending and kinds[v] != "mul":
                pending.remove(v)
                for src, _ in args[v]:
                    pending.symmetric_difference_update([src])
        return {v for v in pending if quad[v] & bit}

    use_origin = origins(0)
    carried = {v for v in origins(cut) if v <= cut}
    fresh = origins(cut) - carried
    assert len(carried) % 2 + len(fresh) % 2 == 1
    branch = "retention" if len(carried) % 2 else "recomputation"
    assert branch == expected
    assert (origin in use_origin) == (expected == "retention")
    assert all(v > cut and kinds[v] == "mul" for v in fresh)

    end = len(args) + 1
    events = [(t, slot, a, v) for t, reads in args.items()
              for slot, (v, a) in enumerate(reads)]
    events += [(end, slot, dst[v], v) for slot, v in enumerate(outs)]
    uses = [e for e in events if e[3] == origin]
    if branch == "retention":
        relay, = uses
        assert kinds[relay[0]] == "copy" and relay[0] <= cut
        charged = {relay}
    else:
        produced, = fresh
        # Charge the actual producer slots and the first actual consumer of its version.
        charged = {e for e in events if e[0] == produced}
        charged.add(next(e for e in events if e[3] == produced))

    reserve = {}
    for e in events:
        t, _, addr, v = e
        if t > cut and states[cut].get(addr) == v:
            reserve.setdefault(v, e)
    reserved = set(reserve.values())
    width = rank_mod([quad[t] << 32 for t in args if t > cut and kinds[t] == "mul"],
                     [quad[v] << 32 | linear[v] for v in reserve])
    pure_rank = rank_mod([], [linear[v] for t, _, _, v in events
                              if cut < t < end and not quad[v]])
    assert pure_rank == 32 and width == 35
    floors = {s: max(width - s, 0) + sum(e[2] > s for e in charged - reserved)
              for s in (16, 25)}
    q4 = sum(addr > 4 and quad[v] != 0 for t, _, addr, v in charged if t < end)
    assert all(floors[s] <= sum(e[2] > s for e in events) for s in floors)
    tier_rows = [k for k, row in enumerate(rows, 1) if
                 row[11] >= floors[16] and row[12] >= floors[25] and row[5] >= q4]
    observed = charged | set(uses)
    combined_q4 = sum(addr > 4 and quad[v] != 0 for t, _, addr, v in observed if t < end)
    observed_rows = [k for k in tier_rows if rows[k - 1][5] >= combined_q4]
    saved = 0
    if rewrite is not None:
        rewritten_cost = trace(name + "_rewrite", rewrite)[0]
        saved = cost - rewritten_cost
        assert saved == (isqrt(scratch - 1) + 1
                         if branch == "retention" else 3)
        if branch == "recomputation":
            assert uses == []
    print(f"{name}: cost={cost} cut={cut} pure={pure_rank} width={width} "
          f"retained={sorted(carried)} fresh={sorted(fresh)}")
    print(f"  originUses={uses} charge={sorted(charged)} reserveOverlap={sorted(charged & reserved)} "
          f"R16>={floors[16]} R25>={floors[25]} Q4>={q4} tier={len(tier_rows)}/21 "
          f"withOldReads={len(observed_rows)}/21 saved={saved} rewrite={sum(448 + saved <= 448 for _ in rows)}/21")
    return tier_rows

trace("baseline", ops)
common_suffix = [ops[3], ops[4], *ops[6:]]
advanced = "mul 41,5,3"
for scratch in (16, 60):
    origin = f"mul {scratch},1,2"
    overwrite = f"copy {scratch},3"
    retention = [origin, ops[0], ops[2], f"copy 25,{scratch}", overwrite, advanced, *common_suffix]
    keep = audit(f"retention_{scratch}", retention, 1, 5, "retention",
                 [ops[1], ops[0], ops[2], overwrite, advanced, *common_suffix])
    assert len(keep) == (21 if scratch == 16 else 0)
    recomputation = [origin, ops[0], ops[2], advanced, overwrite, ops[1], *common_suffix]
    keep = audit(f"recomputation_{scratch}", recomputation, 1, 5, "recomputation",
                 recomputation[1:])
    assert len(keep) == 21

# A live dependency on the relay destination blocks eager retargeting.
# Its old version feeds the first output product through an exact alias of input 3.
blocked = ["copy 25,3", "mul 16,1,2", "mul 40,1,25", ops[2], "copy 25,16",
           "copy 16,3", advanced, *common_suffix]
audit("retention_blocked", blocked, 2, 6, "retention",
      [blocked[0], *blocked[2:4], ops[1], *blocked[5:]])

# The same relay destination is busy, and address 1 changes before the copy.
# Preserve the old address-1 value at 15 until the relay has fired.
hard = ["copy 25,3", "mul 16,1,2", "mul 40,1,25", "copy 15,1", "copy 1,5",
        "copy 25,16", "copy 1,15", ops[2], "copy 16,3", advanced, *common_suffix]
audit("retention_operand_overwritten", hard, 2, 9, "retention")

def invalid(name, instructions):
    try:
        trace(name, instructions)
    except ValueError as e:
        print(name, "rejected:", e)
    else:
        raise AssertionError(f"Unexpected valid rewrite: {name}")

invalid("retention_eager_invalid", [hard[0], ops[1], *hard[2:5], *hard[6:]])
invalid("retention_delay_invalid", [hard[0], *hard[2:5], ops[1], *hard[6:]])

# The original is observed and exactly cancelled before overwrite. This blocks
# unread-write erasure while keeping the coefficient in the fresh branch.
recompute_read = ["mul 16,1,2", ops[0], ops[2], advanced, "sub 63,16,16",
                  "copy 16,3", ops[1], "add 25,25,63", *common_suffix]
audit("recomputation_read", recompute_read, 1, 6, "recomputation")

invalid("recomputation_unread_invalid", recompute_read[1:])
cancellation = [*recompute_read[1:4], "sub 63,1,1", *recompute_read[5:]]
cancelled_cost = trace("recomputation_cancel_rewrite", cancellation)[0]
print("recomputation_cancel_rewrite", "cost", cancelled_cost, "saved", 693 - cancelled_cost)
assert cancelled_cost == 684

# Test every insertion point between birth and relay with the same operands.
# Canonical validation detects both old-destination interference and changed inputs.
def insertion_probe(name, instructions):
    pre, original, *tail = instructions
    relay = tail.index("copy 25,16")
    middle = tail[:relay]
    suffix = tail[relay + 1:]
    assert original == "mul 16,1,2"
    passed = []
    for k in range(len(middle) + 1):
        rewrite = [pre, *middle[:k], ops[1], *middle[k:], *suffix]
        try:
            cost = trace(f"{name}_insertion_{k}", rewrite)[0]
        except ValueError:
            continue
        passed.append((k, cost))
    print(name, "insertion results", passed)
    return passed

assert insertion_probe("retention_operand_overwritten", hard) == [(1, 682), (2, 682)]
no_same_operand_slot = [hard[0], hard[1], hard[3], hard[4], "mul 40,15,25", *hard[5:]]
audit("retention_no_same_operand_slot", no_same_operand_slot, 2, 9, "retention")
assert insertion_probe("retention_no_same_operand_slot", no_same_operand_slot) == []
alias_rewrite = [*no_same_operand_slot[:1], *no_same_operand_slot[2:5],
                 "mul 25,15,2", *no_same_operand_slot[6:]]
assert trace("retention_alias_rewrite", alias_rewrite)[0] == 688
print("retention_alias_rewrite", "cost", 688, "saved", 1)
