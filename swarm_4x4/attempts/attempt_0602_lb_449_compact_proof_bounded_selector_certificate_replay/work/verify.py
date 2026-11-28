from pathlib import Path
from time import monotonic
import json,sys
work=Path(__file__).resolve().parent
sys.path.insert(0,str(work.parents[2]))
import harness
t=monotonic()
data=harness.run_eval('lb',work.parent/'candidate/best_4x4.ir',work.parent/'candidate/lean')
data['wall_seconds']=round(monotonic()-t,2)
(work/'clean-check.json').write_text(json.dumps(data)+'\n')
print(json.dumps(data),flush=True)
