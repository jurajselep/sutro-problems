"""Free neighboring completed-output tiers while scanning the late pair."""
from itertools import combinations
from pathlib import Path
from subprocess import run, TimeoutExpired
import sys

from tier_forest import encode, replay
from forest import Panel, WORK, ea


def scan(anchor, label):
    panel = Panel(anchor.read_text(), (6, 10))
    _, birth, _, reads, _, _ = ea.extract_liveness_and_cliques(panel.program)
    roots = sorted((panel.final[c] for c in (2, 3, 5, 7, 11, 14, 15)))
    hot = [v for v,s in panel.semantic.items()
           if s in (('B',3,1),('B',3,2),('A',1,3)) and reads[v]>1 and v>=32]
    variants = [(*roots,), (hot[-1], *roots), (*hot,*roots)]
    variants += [(*extra, *copies) for extra in combinations(roots,3)
                 for copies in ((), tuple(hot))]
    inp = WORK/(label+'.input')
    counts = {}
    for extra in variants:
        if len(extra)>12:
            continue
        extra = sorted(extra,key=lambda v:(birth[v],v))
        encode(panel,extra,inp)
        cmd = [str(WORK/'tier_forest'),str(inp),'9000','664','184','.4','1','-1']
        try:
            p = run(cmd, capture_output=True, text=True, timeout=1.7, check=True)
            info=p.stderr.strip()
            category='complete' if info.endswith(' 1') else 'trimmed'
        except TimeoutExpired:
            info=category='timeout'
            p=None
        print(extra,info,flush=True)
        counts[category] = counts.get(category,0)+1
        if p:
            for line in p.stdout.splitlines():
                score,exact,ir,metrics,moves = replay(panel,extra,line)
                print('witness',score,exact,metrics,moves,flush=True)
                (WORK/(label+'_best.ir')).write_text(ir)
                return
    print('counts',counts,flush=True)


if __name__ == '__main__':
    scan(Path(sys.argv[1]),sys.argv[2])
