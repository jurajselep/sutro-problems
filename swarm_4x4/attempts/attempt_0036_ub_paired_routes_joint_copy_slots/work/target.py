"""Probe measured near-optimal orders with wider and two-hop copy plans."""
from panel import *

def target_jobs():
    tied = P/'shared_swap/incumbent_49_2_54_1_50_eager_5_3.ir'
    one = P/'best_moved_incumbent.ir'
    late = P/'full/incumbent_12_139_140_1091_anchored_10_0.ir'
    shared = (tied, [3,29,30], (43,59))
    first = (one, [2,3,24,28], (32,44))
    tail = (late, [12,14,24,26], (136,155))
    home = (W/'incumbent.ir', [3,29,30], (43,59))
    batches = [shared, first, home]
    if late.exists():
        batches.append(tail)
    j=0
    for f, roots, (lo,hi) in batches:
        s=Seed(f.read_text())
        actual = {s.roots[v] for o in s.pg.ops if lo<=o.dest<=hi and o.code=='mul'
                  for v in o.srcs}
        copied = {s.roots[o.dest] for o in s.pg.ops if o.code=='copy'}
        for mode, selected in [
                ('single',roots),('relay',roots),('reverse',roots),
                ('single', sorted(actual)),
                ('single',sorted(actual&copied | set(roots))),
                ('relay', sorted(actual&copied | set(roots))),
                ('single', sorted(actual | {16,20})),
                ('reverse',sorted(actual))]:
            yield f'target{j}',str(f),selected,[lo,hi],0,False,mode,666
            j+=1

if __name__=='__main__':
    import warnings
    warnings.filterwarnings('ignore',message='Unrecognized options')
    with Pool(2) as pool:
        for rec in pool.imap_unordered(evaluate,target_jobs()):
            print(json.dumps(rec),flush=True)
            if rec.get('score',667)<667:
                break
