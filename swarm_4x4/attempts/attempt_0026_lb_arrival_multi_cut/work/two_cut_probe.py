"""Two-cut budget feasibility on the attempt 0019 panel DAG."""
from functools import cache
from pathlib import Path
import sys

sys.dont_write_bytecode = True
owner, = Path(__file__).resolve().parents[2].glob("attempt_0019_*")
sys.path.insert(0, str(owner / "work"))
from panel_dp import counts, steps
from itertools import combinations

START = (24,) * 4
END = (0,) * 4


@cache
def unread(state):
    return sum(sum(divmod(panel, 5)) for panel in state)


@cache
def previous(state):
    result = set()
    for index, panel in enumerate(state):
        a, b = divmod(panel, 5)
        for delta, n in ((5, a), (1, b)):
            if n:
                prior = list(state)
                prior[index] -= delta
                prior = tuple(sorted(prior))
                assert state in steps(prior)
                result.add(prior)
    return result


@cache
def transitions(state):
    one = previous(state)
    return sorted(one | {z for y in one for z in previous(y)})


def envelope(state):
    panels = [divmod(panel, 5) for panel in state]
    clean = panels.count((0, 0))
    forced = sum(
        8 - a - b if a and b else 4 if a or b else 0 for a, b in panels
    )
    live = unread(state) + forced + [0, 8, 16, 16, 16][clean]
    early = (4 - max(a for a, _ in panels)) * (4 - max(b for _, b in panels))
    return live, early


def solve(capacity):
    slow_exits = max(0, 16 - capacity)
    slow_arrivals = 32 - capacity

    def prefix(state):
        # Choose the first S arrivals to have fast homes, which minimizes
        # cumulative slow first reads at all cuts simultaneously.
        return max(0, slow_arrivals - unread(state))

    @cache
    def cut_floor(state):
        live, early = envelope(state)
        paid = prefix(state)
        # Exit reads can discharge at most 'early' live obligations.
        # Every slow first arrival still pending must be a non-exit read.
        nonexit_tail = max(slow_arrivals - paid, live - capacity - min(early, slow_exits))
        floor = paid + slow_exits + nonexit_tail
        assert floor >= counts(state, capacity)
        return floor

    @cache
    def search(state):
        if state == END:
            return cut_floor(state), None
        next_floor, successor = min((search(y)[0], y) for y in transitions(state))
        return max(cut_floor(state), next_floor), successor

    budget = search(START)[0]
    residual = budget - slow_arrivals - slow_exits
    path = []
    state = START
    while state is not None:
        path.append(state)
        state = search(state)[1]
    assert max(map(cut_floor, path)) == budget

    # Put the residual non-exit reads after the final arrival. For each
    # partition, the same read events cover middle/suffix firsts and the
    # live/exit constraints at each cut. No copying of events across
    # disjoint segments is permitted.
    assert all(y in transitions(x) for x, y in zip(path, path[1:]))
    pair_count = 0
    for first, second in combinations(path, 2):
        before = prefix(first)
        middle = prefix(second) - before
        suffix = slow_arrivals - prefix(second) + residual + slow_exits
        assert before + middle + suffix == budget
        for cut, tail in ((first, middle + suffix), (second, suffix)):
            live, early = envelope(cut)
            assert tail - max(0, slow_exits - early) >= live - capacity
            assert tail - slow_exits >= slow_arrivals - prefix(cut)
        pair_count += 1

    print(f"S={capacity}, optimum={budget}, states={search.cache_info().currsize}, "
          f"cut_pairs={pair_count}, slow_arrivals={slow_arrivals}, "
          f"slow_exits={slow_exits}, residual={residual}")
    print("  (sorted panels encoded 5a+b, unread count, cut bound)")
    for state in path:
        print(" ", (state, unread(state), cut_floor(state)))


if __name__ == "__main__":
    for s in (9, 16):
        solve(s)
