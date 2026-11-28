"""Split unresolved exact-path cases by the early partial-sum birth gap."""
from seam import W
from resolve import timed
from cut_path import solve

for name,region,(a,b),limits,branch in timed(W/'priced.log'):
    if 'inward' not in name or a not in limits:
        continue
    old_start,old_end = limits[a]
    for start,end in ((old_start,old_start+3),(old_start+4,old_start+11),(old_start+12,old_end)):
        if start > old_end:
            continue
        part = dict(limits)
        part[a] = (start,min(end,old_end))
        solve(f'birth-{name}-{start}',region,(a,b),part,664,3,branch,passes=2)
