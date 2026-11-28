from pathlib import Path
import sys
sys.path.insert(0, str(next(Path(__file__).resolve().parents[2].glob('attempt_0119*/work'))))
from coalesce import ea, moves, rewrite, graph, check

WORK = Path(__file__).resolve().parent
for name in ('twin','control'):
    p,_ = ea.parse_ir_to_ssa((WORK/f'{name}.ir').read_text())
    roots,_ = graph(p)
    for a,b,gap,source,first in moves(p):
        if gap != first:
            continue
        q = rewrite(p,a,b,gap,source)
        score,ir,exact = check(q,670)
        print(name,roots[a],a,b,gap,score,exact,flush=True)
        if ir and roots[a] == 11 and score <= 665:
            (WORK/'probe.ir').write_text(ir)
