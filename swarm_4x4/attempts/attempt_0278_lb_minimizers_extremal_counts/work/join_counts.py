"""Project the ranked window budget on saved count lifts using exact integers."""
from pathlib import Path
import json
from z3 import Int, Optimize, sat

TIERS = (0, 1, 4, 9, 16, 25)
ROOT = Path(__file__).resolve().parents[3]
ARCHIVE = ROOT / "attempts/attempt_0266_lb_minimizers_extremal_counts/work/version_join.json"


def maximize_pressure(lift):
    row, (products, _, distinct) = lift["row"], lift["family"]
    _, nonmul, _, _, _, _, _, _, _, _, _, _, _, cancels = row
    counts = lift["joined"]
    quadratic, exits, muls = (counts[key] for key in ("quadratic", "exit", "mul"))
    model = Optimize()
    low = [Int(f"low_{tier}") for tier in TIERS]
    high = [Int(f"high_{tier}") for tier in TIERS]
    returns = [Int(f"return_{tier}") for tier in TIERS]
    pressure = Int("pressure_4")
    addsub = Int("addsub")
    clean = Int("clean")
    model.add(0 <= clean, 32 <= clean + addsub, addsub <= nonmul)
    model.add(480 + 5 * clean <= 4 * distinct + 8 * products)
    model.add(low[0] >= products, high[0] >= 32)
    for i, (tier, read, exit_count, mul_count) in enumerate(zip(TIERS, quadratic, exits, muls)):
        model.add(low[i] >= 0, high[i] >= 0, low[i] + high[i] == read)
        if i:
            model.add(low[i] <= low[i - 1], high[i] <= high[i - 1])
        if 1 <= tier <= 16:
            model.add(0 <= returns[i])
            model.add(2 * (distinct + returns[i]) + addsub <= 2 * (tier + mul_count + nonmul + cancels))
            if exit_count == 16 - tier and read <= 2:
                model.add(high[i] >= 1)
    model.add(0 <= pressure, pressure <= returns[2] + low[2])
    model.maximize(pressure)
    if model.check() != sat:
        return None
    m = model.model()
    return dict(
        pressure=m.eval(pressure).as_long(),
        returns=m.eval(returns[2]).as_long(),
        low=m.eval(low[2]).as_long(),
        high=m.eval(high[2]).as_long(),
        addsub=m.eval(addsub).as_long(),
    )


if __name__ == "__main__":
    lifts = json.loads(ARCHIVE.read_text())
    results = [{"row": lift["row"], "family": lift["family"], "budgets": maximize_pressure(lift)} for lift in lifts]
    for result in results:
        print(result)
    print(f"Feasible archived lifts: {sum(r['budgets'] is not None for r in results)}/{len(results)}")
