"""Partition timed connected inward spans by producer displacement."""
import argparse
import ast
from pathlib import Path
import re

from seam import W
from cumulative import search

def timed(path):
    last = None
    for line in path.read_text().splitlines():
        if line.startswith('CASE '):
            m = re.fullmatch(r'CASE (\S+) (\[.*\]) (\(.*?\)) (\(.*?\)) (\{.*\}) (None|\(.*\))',line)
            assert m,line
            last = m[1],*(ast.literal_eval(m[i]) for i in (2,3,5,6))
        elif line.startswith('UNKNOWN'):
            yield last

def main():
    p = argparse.ArgumentParser()
    p.add_argument('model',choices=('unsplit','split'))
    p.add_argument('--seconds',type=float,default=3)
    p.add_argument('--cap',type=int,default=664)
    args = p.parse_args()
    for name,region,(a,b),limits,branch in timed(W/'path-inward.log'):
        lo,hi = limits[a]
        if args.model=='unsplit':
            spans = [(lo,hi)]
        else:
            spans = [(lo,min(lo+2,hi)),(lo+3,min(lo+9,hi)),(lo+10,hi)]
        for first,last in spans:
            if first <= last:
                new = dict(limits)
                new[a] = (first,last)
                search(f'{args.model}-{name}-{first}',a,b,set(region),new,args.seconds,args.cap,branch)

if __name__ == '__main__':
    main()
