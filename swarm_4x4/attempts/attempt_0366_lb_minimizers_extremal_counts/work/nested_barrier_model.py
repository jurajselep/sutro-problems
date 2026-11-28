"""Single-cut integer projection with original-input and read-kind accounting."""
import hashlib
import json
import sys
from pathlib import Path

from ortools.sat.python import cp_model

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT))
from scripts.operand_groups import strict_groups

receipt = json.loads(next((ROOT / "attempts").glob("attempt_0219*/work/frontier.json")).read_text())["caps"][0]
raw = next((ROOT / "attempts").glob("attempt_0224*/work/rows448.txt")).read_bytes()
assert hashlib.sha256(raw).hexdigest() == receipt["rows_sha256"]
keys = "frequent products distinct_min distinct_max".split()
accepted = {tuple(g[k] for k in keys) for g in receipt["groups"] if g["surviving_directions"]}
rows = []
for line in raw.splitlines():
    row = tuple(map(int, line.split()))
    group, = strict_groups([row], frequent_surplus=True, small_product_visibility=True)
    if tuple(group[k] for k in keys) in accepted:
        rows.append(row)
assert len(rows) == receipt["surviving_rows"] == 21


def check(row, typed, pivot=None, initial_high=None, high_exit_min=None, exit_cap=True, cut_rank=None, projected_rank=None, high_exits=None):
    _, _, _, n4, m4, q4, t0, _, _, e4, r9, r16, r25, _ = row
    assert (r16, r25) == (20, 10)
    model = cp_model.CpModel()
    cap = (4, 5, 7, 9, 10)
    tails = (t0 + 16, n4 + m4 + q4 + e4, r9, r16, r25, 0)
    fields = "final exit pre pivot input untouched passive nonmul mul quad nonmul_pre mul_pre quad_pre".split()
    band = [{k: model.new_int_var(0, 1 if k == "pivot" else 32 if k in ("input", "untouched", "passive")
                                     else tails[b] - tails[b + 1], f"{k}_{b}")
             for k in fields} for b in range(5)]
    if typed and exit_cap:
        model.add(band[-1]["exit"] <= 2)
    for b, (s, width) in enumerate(zip(band, cap)):
        p, e, t, d, i, u, x, n, m, q = (s[k] for k in fields[:10])
        reads = tails[b] - tails[b + 1]
        live_operands = width - p
        model.add(e <= width)
        model.add(p <= e)
        model.add(d <= live_operands)
        model.add(t + live_operands + e + d <= reads)
        model.add(n + m + q + e == reads)
        if typed:
            model.add(sum(s[k] for k in ("nonmul_pre", "mul_pre", "quad_pre")) == t)
            for kind in ("nonmul", "mul", "quad"):
                model.add(s[kind + "_pre"] <= s[kind])
            model.add(i <= width)
            model.add(u <= i)
            model.add(u <= live_operands)
            model.add(i - u <= t)
            model.add(x <= i)
            # Four occurrences at a multiply-only original address use at
            # least three reads in excess of the resident-address baseline.
            model.add(3 * x <= reads - width)
            model.add(n >= i - x)
            model.add(m >= 4 * x)
            model.add(i + 3 * x + e <= reads)
            if b >= 3:
                model.add(x == 0)
                # Every untouched input above 16 needs a nonmul version
                # read. Reading it via mul first would require an extra
                # original-address read, of which there is at most one.
                model.add(n - s["nonmul_pre"] >= u)
    model.add(sum(s["final"] for s in band) <= 3)
    model.add(sum(s["exit"] for s in band) == 16)
    model.add(sum(s["exit"] for s in band[1:]) == e4)
    model.add(sum(s["pivot"] for s in band) == 1)
    model.add(band[-1]["pivot"] == 0)
    for key, total in (("nonmul", n4), ("mul", m4), ("quad", q4)):
        model.add(sum(s[key] for s in band[1:]) == total)
    if typed:
        model.add(sum(s["input"] for s in band) == 32)
    if pivot is not None:
        model.add(band[pivot]["pivot"] == 1)
    if initial_high is not None:
        model.add(band[4]["input"] == initial_high)
    if high_exit_min is not None:
        model.add(band[4]["exit"] >= high_exit_min)
    if high_exits is not None:
        model.add(band[4]["exit"] == high_exits)
    model.add(band[4]["exit"] <= 1)
    if cut_rank is not None:
        # The Lean projection annihilates every q-zero version. Require
        # enough actual quadratic operational/exit occurrences in each tier.
        for tier, required in zip((3, 4), cut_rank):
            suffix_quad = sum(band[b]["quad"] - band[b]["quad_pre"] +
                              band[b]["exit"] for b in range(tier, 5))
            model.add(required <= suffix_quad)
        # An initial high input cannot be read in the prefix. Its sole
        # appearance after the cut contributes zero in pure quadratic projection.
        # Above 16 there can be one excess read beyond the address reserve.
        high_operational = band[4]["nonmul"] + band[4]["mul"] + band[4]["quad"]
        model.add(cut_rank[1] <= high_operational + band[4]["exit"] - band[4]["untouched"])
        suffix16 = sum(tails[b] - tails[b+1] - band[b]["pre"] for b in (3,4))
        model.add(cut_rank[0] <= suffix16 - band[3]["untouched"] - band[4]["untouched"])
    if projected_rank is not None:
        for tier, required_rank in zip((3, 4), projected_rank):
            suffix_reads = sum(tails[b] - tails[b+1] - band[b]["pre"] for b in range(tier,5))
            pivot_charge = 35 - (16 if tier == 3 else 25) + sum(
                band[b]["pivot"] for b in range(tier,5))
            model.add(suffix_reads >= required_rank)
            model.add(suffix_reads >= pivot_charge)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    result = solver.solve(model)
    if result == cp_model.INFEASIBLE:
        return None
    assert result == cp_model.OPTIMAL
    return [{k: solver.value(v) for k, v in s.items()} for s in band]



if __name__ == "__main__":
    result = {}
    for high in (None, 0, 1, 2):
        table = {}
        for mid_rank, high_rank in [(0,0), (0,1), (0,2), (0,3), (0,4), (3,3), (4,3), (5,3)]:
            for full in ([(0,0), (20,10), (21,10), (20,11)] if not mid_rank and not high_rank else [(0,0), (20,10)]):
                k = (mid_rank, high_rank, *full)
                table[k] = [i for i,row in enumerate(rows) if check(row, True,
                    high_exits=high, cut_rank=(mid_rank,high_rank), projected_rank=full)]
        print("exact high exit count =", high, "survivors =",
              {k:len(v) for k,v in table.items()}, flush=True)
        result[str(high)] = {str(k): v for k,v in table.items()}
    witnesses = [{"row": row, "bands": check(row, True, high_exits=1,
                   cut_rank=(4,3), projected_rank=(20,10))} for row in rows]
    result["one_exit_joint_witnesses"] = [w for w in witnesses if w["bands"] is not None]
    (Path(__file__).parent / "nested_barrier_rows.json").write_text(json.dumps(result, indent=2) + "\n")
