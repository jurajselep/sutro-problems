"""Run exact global tier allocation on distinct frontier-DP traces."""
import argparse
from pathlib import Path
from probe import ea, WORK


def main():
    p=argparse.ArgumentParser()
    p.add_argument('patterns', nargs='+')
    p.add_argument('--cap', type=int, default=666)
    p.add_argument('--prefix', default='polish')
    a=p.parse_args()
    seen=set()
    best=9999
    counts={}
    for path in dict.fromkeys(path for pattern in a.patterns for path in WORK.glob(pattern)):
        pg,_=ea.parse_ir_to_ssa(path.read_text())
        key=(tuple(pg.ops),pg.outputs)
        if key in seen:
            continue
        seen.add(key)
        placement, cost, optimum = ea.solve_tier_exact(pg, cutoff=a.cap, max_tier=8, time_limit=0.75)
        counts[(cost,bool(placement),optimum)]=counts.get((cost,bool(placement),optimum),0)+1
        if placement and cost<best:
            best=cost
            ir=ea.emit_ir_from_ssa(pg,placement)
            assert ea.verify_and_score_ir(ir)==cost
            (WORK/f'{a.prefix}_{cost}.ir').write_text(ir)
            print('new best',path.name,cost,optimum,flush=True)
        if len(seen)%100==0:
            print(len(seen),counts,flush=True)
    print('done',len(seen),counts,flush=True)

if __name__=='__main__':
    main()
