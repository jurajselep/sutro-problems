"""Replay the recorded B-adjoint capture and coupled 665 case without time sweeps."""
from adjoint416 import WORK, extract, packet, lower, checkpoint, parse_ir_to_ssa
from joint416 import Aperture, Trace, optimize, signatures, verify_and_score_ir

control_text = (WORK/"control.ir").read_text()
control = Trace(control_text)
pullback, owners = extract(control.program)
base, _, groups = packet(control.program, pullback, owners)
# One Y[2,0] reader on the first capture, and three on the second.
route = {24: [(82,24,40,((83,1),)),
             (224,82,41,((86,1),(89,1),(92,1)))]}
initial = lower(base, groups, control.program.outputs, route, ((77,80),))
assert initial is not None
ir_path = WORK/"replay-packet.ir"
assert checkpoint(initial, ir_path) == 666
trace = Aperture(ir_path.read_text(), {31}, control)
status, bound, ir = optimize(trace, {6,16,24,31,35,43}, 665, 10.0, True, prune=True)
assert ir and verify_and_score_ir(ir) == 665, (status,bound)
w0, _, r0 = signatures(control.program)
w1, _, r1 = signatures(parse_ir_to_ssa(ir)[0])
assert w0 != w1 and r0 != r1
(WORK/"replay665.ir").write_text(ir)
print(status, bound, verify_and_score_ir(ir))
