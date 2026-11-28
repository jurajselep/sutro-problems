"""Measure output trees and live values at the fixed multiply/copy cuts."""
from collections import Counter
from pathlib import Path
import sys

from pilotlib import ea


def profile(path):
    ir = Path(path).read_text()
    program, physical = ea.parse_ir_to_ssa(ir)
    semantic = ea.decompile_semantics(program)
    _,birth,end,_,_,peak = ea.extract_liveness_and_cliques(program)
    cuts = [i for i,op in enumerate(program.ops,1) if op.code != 'add']
    live = [sum(birth[v] <= t < end[v] for v,tag in semantic.items()
                if tag[0] == 'C' and tag[2] != 15) for t in cuts]
    charges = Counter()
    trees = {}
    for op in program.ops:
        charges[op.code] += sum(ea.addr_cost(physical[v]) for v in op.srcs)
        tag,c,mask = semantic[op.dest]
        if op.code=='add' and tag=='C':
            trees.setdefault(c,[]).append(tuple(sorted(semantic[v][2] for v in op.srcs)))
    charges['exit'] = sum(ea.addr_cost(physical[v]) for v in program.outputs)
    trees = {c:sorted(merges) for c,merges in trees.items()}
    print(path,ea.verify_and_score_ir(ir), 'fixed-cut area',sum(live),'peak',max(live),
          'total SSA span',sum(d-b for b,d in zip(birth,end)), 'SSA peak',peak,dict(charges),
          'balanced',[c for c,m in trees.items() if any(a.bit_count()==b.bit_count()==2 for a,b in m)])
    return trees


base = profile(sys.argv[1])
for path in sys.argv[2:]:
    candidate = profile(path)
    print('changed', {c:m for c,m in candidate.items() if m!=base[c]})
