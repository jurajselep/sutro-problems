"""Select one scored witness per fixed multiply/copy graph and order."""
from pathlib import Path
import sys

from pilotlib import ea

work = Path(__file__).resolve().parent
seen = set()
for path in (work/'control.ir', *sorted(work.parents[1].glob('attempt_*/candidate/best_4x4.ir'), reverse=True)):
    try:
        pg,_ = ea.parse_ir_to_ssa(path.read_text())
        stable = {i:i for i in range(32)}
        signature = []
        for op in pg.ops:
            if op.code=='add':
                continue
            signature.append((op.code, tuple(stable[v] for v in op.srcs)))
            stable[op.dest] = len(stable)
        key = tuple(signature)
        if key in seen:
            continue
        if ea.verify_and_score_ir(path.read_text()) != 665:
            continue
    except (KeyError,ValueError,OSError):
        continue
    seen.add(key)
    print(path.relative_to(work.parent) if path.is_relative_to(work.parent) else '../'+str(path.relative_to(work.parents[1])))
