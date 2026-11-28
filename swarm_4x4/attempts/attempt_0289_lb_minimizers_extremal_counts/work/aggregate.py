"""Replay the archived count lifts and check their aggregate character budgets."""
import importlib.util
import json

from z3 import Int, SolverFor, Sum, sat

from probe_join import SWARM, inv

PAST = next(SWARM.glob("attempts/attempt_0278_*/work/join_counts.py"))
spec = importlib.util.spec_from_file_location("join_counts", PAST)
ranked = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ranked)


def rank_projection(lift):
    p, _, distinct = lift["family"]
    m4 = lift["row"][4]
    m9 = lift["joined"]["mul"][3]
    tag = [Int(f"t_{i}") for i in range(16)]
    support = [Int(f"a_{f}") for f in range(1, 16)]
    half_rank = [Int(f"k_{f}") for f in range(1, 16)]
    products_by_tier = [Int(f"p_{s}") for s in range(3)]
    model = SolverFor("QF_LIA")
    model.set(timeout=5000)
    model.add(*(x >= 0 for x in tag + products_by_tier))
    model.add(Sum(tag) == p, Sum(products_by_tier) == p)
    model.add(products_by_tier[1] + products_by_tier[2] <= m4, products_by_tier[2] <= m9)
    model.add(Sum(support) <= 4 * distinct + 8 * p)
    for f, a, k in zip(range(1, 16), support, half_rank, strict=True):
        active = Sum([n for t, n in enumerate(tag) if inv.dot(f, t)])
        model.add(16 <= k, 2 * k <= a, a <= distinct, a <= 2 * active)
    state = model.check()
    assert state == sat
    witness = model.model()
    assert all(str(witness.eval(h)) == "True" for h in model.assertions())
    return [witness.eval(k).as_long() * 2 for k in half_rank]


def main():
    data = json.loads(ranked.ARCHIVE.read_text())
    assert len(data) == 9
    for lift in data:
        ranked_result = ranked.maximize_pressure(lift)
        assert ranked_result is not None
        print(lift["family"], "SAT", "four-cell pressure", ranked_result["pressure"],
              "ranks", rank_projection(lift))
    print("9/9 aggregate lifts retain the rank/read budgets")


if __name__ == "__main__":
    main()
