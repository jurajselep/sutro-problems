"""Reprice archived full programs and check every emitted witness canonically."""
from importlib.util import module_from_spec, spec_from_file_location
from collections import Counter
import json
from pathlib import Path
import sys

w = Path(__file__).resolve().parent
attempts = w.parents[1]
sys.path.insert(0, str(next(attempts.glob('attempt_0139_*/work'))))
from panels import ea
from certify_panels import lower_bound
spec=spec_from_file_location('independent_locked',attempts.parent/'.locked_eval/evaluator.py')
locked=module_from_spec(spec); spec.loader.exec_module(locked)
seeds = {'base':next((attempts.parent/'snapshots').glob('snap_0146*/best_4x4.ir')),
         'forest':next(attempts.glob('attempt_0184_*/candidate/best_4x4.ir')),
         'replica':next(attempts.glob('attempt_0185_*/candidate/best_4x4.ir'))}
incumbent=ea.verify_and_score_ir(seeds['base'].read_text()); assert incumbent==665
records=[]; best=10**9; ties=0; seen=set(); origins={}
for name in seeds:
    log=(w/(name+'.log')).read_text().splitlines()
    origins[name]=dict(zip(log[-1].split()[::2],map(int,log[-1].split()[1::2])))
    for line in log[:-1]:
        vals=dict(zip(line.split()[::2],map(int,line.split()[1::2])))
        path=w/f'{name}_{vals["record"]}.ir'; source=path.read_text()
        check=ea.verify_and_score_ir(source); assert check==vals['cost']
        trace,_=ea.parse_ir_to_ssa(source); key=(tuple(trace.ops),trace.outputs)
        if key in seen:continue
        seen.add(key); lower=lower_bound(trace)
        assignment,cost,optimum=ea.solve_tier_exact(trace,max_tier=8,time_limit=0.7)
        if assignment is None: witness=source; cost=check
        else:
            witness=ea.emit_ir_from_ssa(trace,assignment)
            assert ea.verify_and_score_ir(witness)==cost
            if cost>check:witness=source;cost=check
        assert lower<=cost
        records.append(dict(seed=name,**vals,full_cost=cost,dual_lower=lower,model_optimal=bool(optimum)))
        if cost<best:
            best=cost; (w/'best_changed.ir').write_text(witness)
        if cost==incumbent:ties+=1
final=locked.independent_verify_ir((w/'best_changed.ir').read_text())
assert final['ub_score']==best
out=dict(control=incumbent,best_changed=best,shortlist=len(seen),ties=ties,
         lower_range=[min(r['dual_lower'] for r in records), max(r['dual_lower'] for r in records)],
         exact_bound_hits=sum(r['dual_lower']==r['full_cost'] for r in records),
         changed_cells_best=[r for r in records if r['full_cost']==best],
         counts=origins,independent=final,records=records)
(w/'pricing.json').write_text(json.dumps(out,indent=2)+'\n')
print('best_changed',best,'from',len(records),'traces','global dual range',out['lower_range'],'tight',out['exact_bound_hits'])
