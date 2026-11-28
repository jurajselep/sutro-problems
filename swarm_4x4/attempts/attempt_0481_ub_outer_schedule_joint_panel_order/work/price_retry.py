"""Revisit recorded UNKNOWN cut families using repeated priced tier matching."""
import argparse
from seam import W
from resolve import timed
from cut_path import solve

p = argparse.ArgumentParser()
p.add_argument('suites',nargs='+')
p.add_argument('--seconds',type=float,default=5)
p.add_argument('--passes',type=int,default=2)
p.add_argument('--cap',type=int,default=664)
args = p.parse_args()
for suite in args.suites:
    for name,region,target,limits,branch in timed(W/f'{suite}.log'):
        solve(f'priced-{name}',region,target,limits,args.cap,args.seconds,branch,args.passes)
