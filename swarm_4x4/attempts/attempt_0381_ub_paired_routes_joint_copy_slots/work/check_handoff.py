"""Verify the selected semantic handoff against actual address-1 instructions."""
from pathlib import Path
import sys

from search_scipy import ea

program, addresses = ea.parse_ir_to_ssa(Path(sys.argv[1]).read_text())
tags = ea.decompile_semantics(program)
for donor, reduction_tag, target in (
    (('C',15,8),('C',15,15),('B',3,2)),
    (('C',6,14),('C',6,15),('B',3,1)),
):
    landing = [
        i for i, op in enumerate(program.ops) if op.code == 'copy'
        and tags[op.dest] == target and addresses[op.dest] == 1
    ]
    assert len(landing) == 1
    i = landing[0]
    reduction = program.ops[i-1]
    assert tags[reduction.dest] == reduction_tag and addresses[reduction.dest] != 1
    assert any(tags[s] == donor and addresses[s] == 1 for s in reduction.srcs)
    capture = program.ops[i]
    relay = program.ops[i+1]
    assert relay.code == 'copy' and relay.srcs == (capture.dest,)
    hot = [j+1 for j,op in enumerate(program.ops) if op.code == 'mul' and capture.dest in op.srcs]
    backup = [j+1 for j,op in enumerate(program.ops) if op.code == 'mul' and relay.dest in op.srcs]
    assert len(hot) == 1 and len(backup) == 3 and i+2 < min(hot+backup)
    print(f'{target} donor reduction at {i}, capture at {i+1}, relay at {i+2}, product reads {hot} and {backup}')
