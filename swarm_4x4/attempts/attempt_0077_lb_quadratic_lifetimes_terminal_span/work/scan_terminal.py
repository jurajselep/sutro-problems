from collections import Counter
from pathlib import Path
import contextlib
import importlib.util
import io

source = Path(__file__).resolve().parents[2] / 'attempt_0070_lb_minimizers_extremal_counts/work/combine.py'
spec = importlib.util.spec_from_file_location('frozen_counts', source)
model = importlib.util.module_from_spec(spec)
spec.loader.exec_module(model)

for cut in (False, True):
    with contextlib.redirect_stdout(io.StringIO()):
        rows = model.solve(437, True, cut, cut).rows
    classes = Counter((r[7], r[9], r[5]) for r in rows)
    print('seventh-write cuts', cut, 'rows', len(rows), 'by (P,E4,Q4):', sorted(classes.items()))
    print('Q4>=2:', sum(r[5]>=2 for r in rows))
    print('Q4>=2 if E4=12:', sum(r[9]!=12 or r[5]>=2 for r in rows))
    if cut:
        for r in sorted(rows):
            print(r)
