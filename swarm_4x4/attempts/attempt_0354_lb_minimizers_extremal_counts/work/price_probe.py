"""Check rational dual cut prices for the derivative-restricted recolorings."""
from collections import Counter
from fractions import Fraction
import json

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix

from joined_recolor import KEYS, SWARM, WORK, versions_and_ranks


def price(versions, mandatory, capacities, rate):
    bands = len(rate)
    ticks = sorted({v.birth for v in versions})
    live = [set(j for j, v in enumerate(versions)
                if v.birth <= t <= max(v.reads, default=v.birth)) for t in ticks]
    widest = max(len(required & mandatory) for required in live)
    if widest > sum(capacities):
        return None, [], widest
    cuts = [(slot, band) for slot in range(len(ticks)) for band in range(len(capacities))]
    choices = [(j, b) for j in range(len(versions)) for b in range(bands)
               if b + 1 < bands or j not in mandatory]
    weight = [len(v.reads) for v in versions]
    incidence = lil_matrix((len(cuts), len(choices)))
    assignment = lil_matrix((len(versions), len(choices)))
    for c, (j, b) in enumerate(choices):
        assignment[j, c] = 1
        for i, (slot, band) in enumerate(cuts):
            if b == band and j in live[slot]:
                incidence[i, c] = 1
    result = linprog([rate[b] * weight[j] for j, b in choices],
                     A_ub=incidence.tocsc(), b_ub=[capacities[b] for _, b in cuts],
                     A_eq=assignment.tocsc(), b_eq=np.ones(len(versions)), method="highs")
    assert result.success, result.message
    prices = [Fraction(float(-x)).limit_denominator(10**5) for x in result.ineqlin.marginals]
    assert all(p >= 0 for p in prices)
    fees = [[Fraction(0)] * bands for _ in versions]
    for (slot, b), p in zip(cuts, prices, strict=True):
        if p:
            for j in live[slot]:
                fees[j][b] += p
    certificate = sum(min(rate[b] * weight[j] + fees[j][b]
                          for b in range(bands - int(j in mandatory)))
                      for j in range(len(versions)))
    certificate -= sum(p * capacities[b] for (_, b), p in zip(cuts, prices, strict=True))
    assert abs(float(certificate) - result.fun) < 1e-6
    if rate[0] == 0 and all(p.denominator == 1 for p in prices):
        slope = rate[-1] - 1
        full = (1 + slope) * sum(weight)
        residual = sum(max(0, (1 + slope) * weight[j] - low,
                           slope * weight[j] - middle)
                       for j, (low, middle, _) in enumerate(fees))
        penalty = sum(min(max(0, fees[j][0] - (1 + slope) * weight[j]),
                          max(0, fees[j][1] - slope * weight[j]))
                      for j in mandatory)
        capacity_price = sum(p * capacities[b] for (_, b), p in zip(cuts, prices, strict=True))
        # Match the nonnegative truncated natural subtractions in Lean.
        assert full + penalty - capacity_price - residual == certificate
    sharp_cuts = [(ticks[slot], b, str(p)) for (slot, b), p in
                  zip(cuts, prices, strict=True) if p]
    return certificate, sharp_cuts, widest


def main():
    source = next((SWARM / "attempts").glob("attempt_0323_*/work/traces448.json"))
    results = []
    for trace in json.loads(source.read_text())["paths"]:
        versions, _, ranks = versions_and_ranks(trace)
        mandatory = {j for j, r in enumerate(ranks)
                     if r < 4 and len(versions[j].reads) == 1}
        row = dict(zip(KEYS, trace["row"], strict=True))
        witness = dict(row=trace["row"], required=len(mandatory))
        for slope in (0, 1, 4, 8, 32):
            bound, prices, widest = price(versions, mandatory, (16, 9), (0, 1, 1+slope))
            if bound is None:
                assert widest > 25
                witness.update(joint="capacity", live=widest)
                break
            if bound > row["r16"] + slope * row["r25"]:
                witness.update(joint="weighted", bound=str(bound), slope=slope,
                               limit=row["r16"] + slope * row["r25"], prices=prices)
                break
        else:
            witness["joint"] = "undecided"

        # Combine tiers 6 and above at price 6, allowing unlimited high capacity.
        bound, prices, widest = price(versions, mandatory, (1, 3, 5, 7, 9), tuple(range(1, 7)))
        if bound is None:
            witness.update(cost="capacity")
        else:
            witness.update(cost="weighted" if bound > 448 else "undecided",
                           cost_bound=str(bound), cost_prices=prices)
        results.append(witness)
    for key in ("joint", "cost"):
        print(key, Counter(r[key] for r in results))
    (WORK / "price_probe.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()
