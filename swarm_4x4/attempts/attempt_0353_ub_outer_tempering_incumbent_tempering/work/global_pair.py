"""Allow all owners to choose capture/reduction variants on the retained product ranks."""
from pathlib import Path
import sys
from joint_tail import CONTROL, TailTrace, Trace, optimize
from packet import routes, signature
from exact_alloc import parse_ir_to_ssa, verify_and_score_ir

path = Path(sys.argv[1])
text = path.read_text()
control = Trace(CONTROL)
trace = TailTrace(text,control,set())
status, bound, ir = optimize(trace,set(range(48)),664,float(sys.argv[3]),True,prune=True)
print("global",status,bound,flush=True)
if ir:
    pg,_ = parse_ir_to_ssa(ir)
    if signature(pg)!=signature(control.program) and routes(pg)!=routes(control.program):
        Path(sys.argv[2]).write_text(ir)
        print("best",verify_and_score_ir(ir),flush=True)
    else:
        print("filtered",verify_and_score_ir(ir),flush=True)
