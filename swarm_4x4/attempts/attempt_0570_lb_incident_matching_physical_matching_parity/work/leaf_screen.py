"""Count the exception assignments excluded by the physical active-leaf theorem."""
from itertools import combinations
from math import comb

inverse = (0,1,9,14,13,11,7,6,15,2,12,5,10,4,3,8)
def mask(tag, coordinates):
    return sum(1 << f for f in range(1,16) if (tag & coordinates[f]).bit_count()%2)

visibility = [mask(tag,range(16)) for tag in range(1,16)]
functional = [mask(h,inverse) for h in range(16)]
full = (1<<16)-2
for high,near,profiles in [(4,0,2),(3,1,1),(3,2,1)]:
    blocked = 0
    for exc in combinations(range(1,16),high+near):
        ordinary = full ^ sum(1<<s for s in exc)
        coverage = 0
        for v in visibility:
            if any(v & ordinary & ~d == 0 for d in functional):
                coverage |= v
        if coverage != full:
            blocked += 1
    scale = comb(high+near,near)*profiles
    print(high, near, blocked*scale, 'out of', comb(15,high+near)*scale)
