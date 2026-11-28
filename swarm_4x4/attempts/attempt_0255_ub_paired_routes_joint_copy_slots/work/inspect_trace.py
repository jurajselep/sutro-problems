from semantic_scout import Trace
from pathlib import Path
t=Trace(Path('work/control.ir'))
for i,k in enumerate(t.order):
    print(i, t.ops[k], k)
