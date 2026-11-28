"""Check every family finalist with the canonical polynomial simulator."""
from pathlib import Path
from time import perf_counter
import json,sys
work=Path(__file__).resolve().parent
sys.path.insert(0,str(work.parents[3]))
from matmul import score_4x4
programs={}
for row in (work/'full.txt').read_text().splitlines():
    if row.startswith('total'): continue
    name,score=row.split()
    ir=(work/name).read_text()
    if ir in programs: assert programs[ir]==int(score)
    programs[ir]=int(score)
start=perf_counter()
for ir,score in programs.items(): assert score_4x4(ir)==score
elapsed=perf_counter()-start
out=dict(distinct_full_checks=len(programs),seconds=elapsed,full_symbolic_checks_per_second=len(programs)/elapsed,minimum=min(programs.values()))
for path in ['winner.ir','polished.ir']:
    if (work/path).exists():out[path]=score_4x4((work/path).read_text())
(work/'checks.json').write_text(json.dumps(out)+'\n');print(out)
