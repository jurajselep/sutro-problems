"""Minimize the peak coarse panel-cut lower bound over monotone unread-input paths."""
from itertools import combinations_with_replacement
from functools import cache


@cache
def steps(state):
    result = set()
    for k, x in enumerate(state):
        a, b = divmod(x, 5)
        for delta, n in ((5, a), (1, b)):
            if n < 4:
                y = list(state)
                y[k] += delta
                result.add(tuple(sorted(y)))
    return result


def counts(state, capacity):
    panels = [divmod(x, 5) for x in state]
    u = sum(a + b for a, b in panels)
    clean = panels.count((0, 0))
    forced = sum(8-a-b if a and b else 4 if a or b else 0 for a,b in panels)
    h = u + forced + [0, 8, 16, 16, 16][clean]
    early = (4-max(a for a,b in panels))*(4-max(b for a,b in panels))
    s = capacity
    return max(0,32-u-s)+max(0,h-s)+max(0,16-s-early)


def solve(s):
    @cache
    def search(state):
        if state == (24,24,24,24):
            return counts(state,s)
        next1 = steps(state)
        next2 = set().union(*(steps(y) for y in next1))
        return max(counts(state,s), min(search(y) for y in next1 | next2))
    return search((0,0,0,0))

if __name__ == '__main__':
    for s in [4,9,16,25]:
        print(s,solve(s),flush=True)
