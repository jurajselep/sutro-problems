"""Find inexpensive merged traces before testing shortened lifetimes."""
from pathlib import Path
import argparse
from collections import Counter

from exchange import ea, make_case, valid


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('paths',type=Path,nargs='+')
    args=ap.parse_args()
    scores=Counter()
    for path in args.paths:
        for case in make_case(path):
            a,b,root,readers,nodes,cuts,span,outputs,loc=case
            ops=list(nodes.values())
            first=next(i for i,op in enumerate(ops) if op.dest in readers)
            ops.insert(first,ea.SSAOp('copy',a,(root,)))
            p=valid(ops,outputs)
            if p is None:
                continue
            _,score,exact=ea.solve_tier_exact(p,time_limit=0.7)
            scores[score,exact]+=1
            if score<=666:
                last=max(i for i,op in enumerate(ops) if op.dest in readers)
                print(path.parent.parent.name,root,a,b,score,exact,'shortened by',span-last+first,flush=True)
    print(dict(scores),flush=True)

if __name__=='__main__':
    main()
