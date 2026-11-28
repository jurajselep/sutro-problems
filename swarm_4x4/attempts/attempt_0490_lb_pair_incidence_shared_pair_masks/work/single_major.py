from itertools import combinations

INVERSE = [0, 1, 9, 14, 13, 11, 7, 6, 15, 2, 12, 5, 10, 4, 3, 8]
F = range(1, 16)

def bit(f, t):
    return (f & t).bit_count() % 2

def mask(f, g):
    return (1 << f) | (1 << g)

fail = {(t, l): sum(
    1 << f for f in F if bit(f, t) and not bit(INVERSE[f], l)
) for t in F for l in range(16)}
assert min(v.bit_count() for v in fail.values()) == 2

eligible = {}
for p in combinations(F, 2):
    eligible[p] = {t for t in F
                   if any(fail[t, l] & ~mask(*p) == 0 for l in range(16))}
assert max(map(len, eligible.values())) == 1

counts = [0, 0, 0]
for h in F:
    for a,b in combinations((f for f in F if f != h), 2):
        good = eligible[tuple(sorted((h,a)))] | eligible[tuple(sorted((h,b)))]
        counts[len(good)] += 1
        for allocation in range(13):
            tags = list(good)
            if not tags:
                continue
            if len(tags) == 1:
                tags *= 2
            cuts = [[f for f in F if not bit(f,t)] for t in tags]
            counts_by_tag = (allocation, 12-allocation)
            assert any(
                194 + sum(n * sum(bit(f,t) for f in cut)
                          for n,t in zip(counts_by_tag,tags)) < 224
                for cut in cuts
            )
print('One-major, two-near masks by eligible leaf tag count:', counts)
