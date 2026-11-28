from importlib.util import module_from_spec,spec_from_file_location
from pathlib import Path
import json,sys
w=Path(__file__).resolve().parent
sys.path.insert(0,str(next(w.parents[1].glob('attempt_0139_*/work'))))
from panels import ea
from certify_panels import lower_bound
spec=spec_from_file_location('locked',w.parents[2]/'.locked_eval/evaluator.py'); gate=module_from_spec(spec);spec.loader.exec_module(gate)
prefix, base_file, winner_file, evidence = sys.argv[1:] if len(sys.argv)>1 else ('retimed','best_changed.ir','final_changed.ir','retime.json')
base=(w/base_file).read_text(); best=ea.verify_and_score_ir(base);best_ir=base; rows=[]
for path in sorted(w.glob(prefix+'_*.ir')):
    ir=path.read_text(); native=ea.verify_and_score_ir(ir); trace,_=ea.parse_ir_to_ssa(ir); lower=lower_bound(trace)
    assignment,cost,opt=ea.solve_tier_exact(trace,max_tier=8,time_limit=0.7)
    if assignment is not None:
        output=ea.emit_ir_from_ssa(trace,assignment); assert ea.verify_and_score_ir(output)==cost
        if cost<native: ir=output; native=cost
    rows.append((path.name,native,lower));assert native>=lower
    if native<best:best=native;best_ir=ir
assert rows
(w/winner_file).write_text(best_ir)
out=dict(best=best, rows=rows, report=gate.independent_verify_ir(best_ir)); (w/evidence).write_text(json.dumps(out,indent=2)+'\n'); print(best,len(rows),min(r[2] for r in rows))
