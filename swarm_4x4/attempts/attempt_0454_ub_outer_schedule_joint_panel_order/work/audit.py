"""Compare the placed witness with dispatch in fixed-op coordinates."""
import argparse
from collections import Counter
from math import isqrt
from pathlib import Path

from beam import ea, span
from screen import cuts, lifetimes


def details(p):
    pg, addresses = ea.parse_ir_to_ssa(Path(p).read_text())
    sem = ea.decompile_semantics(pg)
    fixed = tuple((op.code,sem[op.dest],tuple(sem[v] for v in op.srcs))
                  for op in pg.ops if op.code!='add')
    geometry = {i:[] for i in range(16)}
    for (g,r),op in zip(list(cuts(pg))[1:],pg.ops):
        if op.code=='add':
            _,c,_ = sem[op.dest]
            a,b = sorted(sem[v][2] for v in op.srcs)
            geometry[c].append((g,r,a,b))
    byop = Counter()
    for op in pg.ops:
        byop[op.code] += sum(isqrt(addresses[v]-1)+1 for v in op.srcs)
    byop['exit'] = sum(isqrt(addresses[v]-1)+1 for v in pg.outputs)
    return pg,fixed,geometry,byop


def pressure(pg, panel):
    sem = ea.decompile_semantics(pg)
    selected = [v for v,(tag,c,mask) in sem.items() if tag=='C' and c in panel and mask!=15]
    b,d,_ = lifetimes(pg)
    last = {g:i for i,(g,_) in enumerate(cuts(pg))}
    counts = [sum(b[v]<=i<d[v] for v in selected) for i in last.values()]
    return sum(counts),max(counts)


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument('ir')
    args=cli.parse_args()
    control,fixed,old,_ = details(Path(__file__).with_name('control.ir'))
    pg,seq,new,cost = details(args.ir)
    assert seq==fixed
    changed=[]
    for c,route in new.items():
        if route==old[c]:
            continue
        if sorted((a,b) for _,_,a,b in route)!=sorted((a,b) for _,_,a,b in old[c]):
            changed.append(c)
        print('output',divmod(c,4),old[c],route)
    print('structure changed',changed,'span',span(control),span(pg))
    print('changed-tree panel pressure',pressure(control,changed),pressure(pg,changed))
    print('all outputs pressure',pressure(control,range(16)),pressure(pg,range(16)),
          'cost',dict(cost),sum(cost.values()))
    assert ea.verify_and_score_ir(Path(args.ir).read_text()) == sum(cost.values())


if __name__=='__main__':
    main()
