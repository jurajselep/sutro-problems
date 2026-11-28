from itertools import combinations
from math import isqrt
from time import perf_counter
import json

# Prices are monotone integral minorants of the real cost in tiers 1–7.
# The final price applies to all addresses above 36.
start = perf_counter()
width = 35
tiers = tuple(range(1, 8))
tested = 0
best = []
seen = set()
for indices in combinations(range(14), 7):
    prices = tuple(i - j for j, i in enumerate(indices))
    if any(p > t for p, t in zip(prices, tiers)):
        continue
    for reward in set(prices):
        tested += 1
        penalties = tuple(max(0, reward - p) for p in prices)
        assert penalties[-1] == 0
        value = reward * width - sum((2*t-1)*d for t,d in zip(tiers,penalties))
        primal = sum(prices[isqrt(a-1)] for a in range(1,width+1))
        assert value <= primal
        seen.add(value)
        best.append((value, prices, reward, penalties))
elapsed = perf_counter() - start
winners = [row for row in best if row[0] == max(best)[0]]
print(json.dumps(dict(width=width, certificates=tested, price_vectors=len({x[1] for x in best}),
                      distinct_floors=len(seen), winners=winners, seconds=elapsed,
                      certificates_per_second=tested/elapsed)))
