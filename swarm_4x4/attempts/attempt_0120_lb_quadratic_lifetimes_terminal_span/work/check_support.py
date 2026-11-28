"""Compare the support solver against exhaustive physical subset enumeration."""
from itertools import combinations
from random import Random

from residual_probe import rank_mod, reduction, support_floor


def brute_force(sources, free, targets):
    for count in range(len(sources) + 1):
        for subset in combinations(sources, count):
            if rank_mod([*free, *subset], targets) == 0:
                return count
    raise AssertionError("target not reachable")


rng = Random(120)
for _ in range(1000):
    sources = [rng.randrange(64) for _ in range(rng.randrange(9))]
    free = [rng.randrange(64) for _ in range(rng.randrange(4))]
    targets = []
    for _ in range(rng.randrange(5)):
        target = 0
        for vector in sources + free:
            if rng.getrandbits(1):
                target ^= vector
        targets.append(target)
    project = reduction(free)
    assert all(project(v) == 0 for v in free)
    floor, _, exact = support_floor(list(map(project, sources)), list(map(project, targets)))
    assert exact and floor == brute_force(sources, free, targets)
print("1,000 deterministic seeded support cases match exhaustive enumeration")
