import json, heapq, sys
from collections import Counter
from pathlib import Path
w=Path(__file__).resolve().parent;sys.path.insert(0,str(next(w.parents[1].glob('attempt_0112_*/work'))))
from probe import assign,ea
def replay(pr,chosen,birth,end):
    mapping={}
    # Physical slots are either a 1..25 pool or a distinct high pool. Reuse
    # both to reduce nominal physical cost while keeping the exact R25 split.
    for low in (True,False):
        ids=[v for v in range(len(birth)) if (v in chosen)==low]
        heap=list(range(1,26) if low else range(26,26+len(ids)));heapq.heapify(heap);live=[]
        for v in sorted(ids,key=lambda x:(birth[x],x)):
            while live and live[0][0]<=birth[v]:heapq.heappush(heap,heapq.heappop(live)[1])
            mapping[v]=heapq.heappop(heap);heapq.heappush(live,(end[v],mapping[v]))
    return ea.emit_ir_from_ssa(pr,mapping)
files=sorted((w/'coverage').glob('life_*.ir'));assert files
best=None;hist=Counter()
for f in files:
    pr,_=ea.parse_ir_to_ssa(f.read_text());q,chosen,birth,end=assign(pr);hist[q]+=1
    if best is None or q<=best[0]:
        ir=replay(pr,chosen,birth,end);sc=ea.verify_and_score_ir(ir)
        lines=ir.splitlines()
        actual=sum(int(a)>25 for line in lines[1:-1] for a in line.split()[1].split(',')[1:])+sum(int(a)>25 for a in lines[-1].split(','))
        assert actual==q
        if best is None or (q,sc)<best[:2]:
            best=(q,sc,f.name);(w/'cut-flow-best.ir').write_text(ir)
out={'strata':len(files),'flow_min_r25_distribution':hist,'best_r25_cost_file':best}
(w/'coverage.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
