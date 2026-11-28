from random import Random
from joint_probe import frontier
from summarize import pareto


def span(vectors):
    seen = {0}
    for v in vectors:
        seen |= {x ^ v for x in seen}
    return seen


rng = Random(207)
for case in range(200):
    boundary = [(a, rng.randrange(1, 32)) for a in (1, 2, 5, 6)]
    fresh = {t: (rng.choice((1, 5)), rng.randrange(1, 32)) for t in (1, 3, 5)}
    residual, quad, groups = {}, {}, {0: []}
    for t in (2, 4, 6):
        residual[t] = rng.choice(sorted(span(q for _, q in boundary)))
        quad[t] = residual[t] ^ rng.choice(sorted(span(q for j, (_, q) in fresh.items() if j < t)))
        groups[0].append((t, residual[t]))
    sources = [(0, a, q) for a, q in boundary] + [(t, a, q) for t, (a, q) in fresh.items()]
    for variant in ('pooled', 'deadline', 'split'):
        feasible = []
        for mask in range(1 << len(sources)):
            chosen = [source for i, source in enumerate(sources) if mask >> i & 1]
            for t, r in groups[0]:
                eligible = [q for j, a, q in chosen if variant == 'pooled' or j < t]
                if variant == 'split':
                    if r not in span(q for j, a, q in chosen if not j):
                        break
                    if (r ^ quad[t]) not in span(q for j, a, q in chosen if 0 < j < t):
                        break
                elif quad[t] not in span(eligible):
                    break
            else:
                feasible.append((sum(a <= 4 for _, a, _ in chosen), sum(a > 4 for _, a, _ in chosen)))
        assert pareto(feasible) == frontier(boundary, fresh, groups, quad, 6, 4, variant, {1: 10, 5: 10})
print('600 exact CP-SAT frontiers matched exhaustive subset search')
