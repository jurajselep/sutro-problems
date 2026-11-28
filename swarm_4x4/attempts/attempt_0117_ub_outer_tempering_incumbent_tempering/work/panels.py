"""Reschedule adjoint products around shared operands and regenerate copy routes."""
from itertools import permutations
from collections import defaultdict
import time

from adjoint import WORK, derive, lower, measure

def schedules(terms):
    # Coordinates of the adjoint tensor: new row, inner and column.
    coordinate = lambda term: (term[1] // 4, term[1] % 4, term[3] % 4)
    ranks = [{}, {}, {}]
    for term in terms:
        for rank, value in zip(ranks, coordinate(term)):
            rank.setdefault(value, len(rank))
    for axes in permutations(range(3)):
        for width in (8, 16, 32, 64):
            for flip in (False, True):
                order = []
                for start in range(0, 64, width):
                    def key(term):
                        cell = coordinate(term)
                        return tuple(((-1 if flip and u == 1 else 1) *
                                      ranks[a][cell[a]]) for u, a in enumerate(axes))
                    order.extend(sorted(terms[start:start+width], key=key))
                yield (axes, width, flip), order
    for inner in permutations(range(4)):
        # Keep the relative order inherited from the incumbent in each
        # adjoint inner-index panel. Reflect alternate panels.
        panels = [[term for term in terms if coordinate(term)[1] == i] for i in inner]
        yield ("panel", inner), sum([p[::(-1 if n % 2 else 1)]
                                    for n, p in enumerate(panels)], [])

def routes_for(terms, sides, single=False, gaps=2):
    routes = []
    for side in sides:
        by_value = defaultdict(list)
        for pos, term in enumerate(terms):
            by_value[term[side]].append(pos)
        for value, positions in by_value.items():
            groups = [[positions[0]]]
            for pos in positions[1:]:
                if pos - groups[-1][-1] <= gaps:
                    groups[-1].append(pos)
                else:
                    groups.append([pos])
            for group in groups:
                if len(group) >= 2 or single:
                    routes.append((value, group[0], tuple(group)))
    return routes

def main():
    seeds = derive((WORK / "incumbent.ir").read_text())
    best = 787
    winners = []
    seen = set()
    start = time.monotonic()
    for desc, terms in schedules(seeds):
        if time.monotonic() - start > 100:
            break
        sig = tuple(t[0] for t in terms)
        if sig in seen:
            continue
        seen.add(sig)
        for label, sides, single, gaps in [
            ("bare", (), False, 1), ("left", (1,), False, 2),
            ("right", (2,), False, 2), ("dual", (1, 2), False, 2),
            ("left-all", (1,), True, 2), ("right-all", (2,), True, 2),
            ("wide", (1, 2), False, 6),
        ]:
            routes = routes_for(terms, sides, single, gaps)
            program = lower(terms, routes)
            cost, exact, ir = measure(program, .4, min(best+20, 788))
            print(desc, label, len(routes), cost, exact, bool(ir), flush=True)
            if ir and cost < best:
                best = cost
                (WORK / "panels_best.ir").write_text(ir)
                (WORK / f"panels_{cost}.ir").write_text(ir)
                winners.append((cost, desc, terms, routes))
                print("BEST", cost, desc, label, flush=True)
    if winners:
        import json
        (WORK / "panels_best.json").write_text(json.dumps(winners[-1]))
def outer_seed():
    terms = derive((WORK / "incumbent.ir").read_text())
    order = next(order for name, order in schedules(terms)
                 if name == ("panel", (0, 1, 2, 3)))
    score, exact, ir = measure(lower(order, routes_for(order, (1, 2), gaps=6)))
    assert exact and score == 698
    (WORK / "outer_snake.ir").write_text(ir)
    print("reflected adjoint panels", score)


if __name__ == "__main__":
    import sys
    if sys.argv[1:] == ["--outer"]:
        outer_seed()
    else:
        main()
