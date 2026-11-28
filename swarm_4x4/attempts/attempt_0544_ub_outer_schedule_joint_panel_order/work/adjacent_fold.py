"""Interleave the next staging panel through a shared A[1,1] consumer."""
import argparse
from cut_path import solve

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('cap',type=int)
    parser.add_argument('--seconds',type=float,default=1)
    args=parser.parse_args()
    region=list(range(19,32))+[33,35,36]
    for first in (20,23,26,29):
        first_branch=[(first,q) for q in (20,23,26,29) if q!=first]
        for crossing in [(36,24),(24,36)]:
            for low,high in [(27,30),(31,35)]:
                bounds={i:(i-5,i+5) for i in region}
                bounds.update({19:(17,20),24:(low,high)})
                solve(f'adjacent-{args.cap}-{first}-{crossing[0]}-{low}',region,(24,89),
                      bounds,args.cap,args.seconds,first_branch+[crossing],2)

if __name__=='__main__':
    main()
