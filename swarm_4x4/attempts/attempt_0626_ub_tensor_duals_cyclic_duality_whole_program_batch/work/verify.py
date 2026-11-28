"""Cross-check both construction winners and measure full symbolic verification throughput."""
from pathlib import Path
from time import perf_counter
import json,sys
work=Path(__file__).resolve().parent
sys.path.insert(0,str(work.parents[3]))
from matmul import score_4x4
result={}
for path in ['winner.ir','polished.ir']:
    ir=(work/path).read_text()
    start=perf_counter();score=score_4x4(ir);end=perf_counter()
    result[path]={'score':score,'seconds':end-start}
print(json.dumps(result))
