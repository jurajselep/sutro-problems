from cut_path import solve
from fan import output_suffix

for stages in ({94},{94,96,109,127}):
    region = stages | set().union(*(output_suffix(i) for i in (106,125,131)))
    for advances in [(4,10,1),(3,3,1),(1,1,1)]:
        limits = {b:(90,b-advance) for b,advance in zip((107,126,136),advances)}
        solve(f'triple-cal-{len(stages)}-{advances[0]}',sorted(region),(68,126),limits,665,3,
              [(106,125),(125,131)],passes=2)
