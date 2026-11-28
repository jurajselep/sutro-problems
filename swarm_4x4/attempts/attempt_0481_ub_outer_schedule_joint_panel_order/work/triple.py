"""Test whether all three A[3,3] finishing branches can cross their cuts."""
from itertools import permutations
from cut_path import solve
from fan import output_suffix

for count, stages in [(1,{94}),(4,{94,96,109,127})]:
    region = stages | set().union(*(output_suffix(i) for i in (106,125,131)))
    limits = {107:(90,106),126:(90,125),136:(90,135)}
    # A complete ordering of the three product consumers.
    for products in permutations((106,125,131)):
        key = '-'.join(map(str,products))
        solve(f'triple-{count}-{key}',sorted(region),(68,126),limits,664,4,
              list(zip(products,products[1:])),passes=2)
