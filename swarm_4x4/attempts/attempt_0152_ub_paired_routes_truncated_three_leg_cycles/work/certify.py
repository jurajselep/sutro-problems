from collections import Counter,defaultdict
import json,sys
from pathlib import Path
w=Path(__file__).resolve().parent
sys.path.insert(0,str(next(w.parents[1].glob("attempt_0139_*/work"))))
from certify_panels import lower_bound
from panels import ea
from math import isqrt

def score_parts(path):
    lines=path.read_text().splitlines()
    value=defaultdict(int)
    for line in lines[1:-1]:
        if not line.strip():continue
        op,args=line.split()
        for reg in map(int,args.split(',')[1:]):value[op]+=isqrt(reg-1)+1
    value['exit']=sum(isqrt(int(s)-1)+1 for s in lines[-1].split(','))
    assert sum(value.values())==ea.verify_and_score_ir(path.read_text())
    return value

def main():
    saved=w/'best_orbit.ir'
    out={}
    for p in (w/'control.ir',saved):
        prog,_=ea.parse_ir_to_ssa(p.read_text())
        score=ea.verify_and_score_ir(p.read_text())
        bound=lower_bound(prog)
        assert bound<=score
        out[p.name]={'canonical':score,'integer_dual_floor_for_fixed_topology_and_schedule':bound,
            'op_counts':Counter(op.code for op in prog.ops),'read_cost_breakdown':score_parts(p)}
    (w/'certification.json').write_text(json.dumps(out,indent=2)+'\n')
    print(out)
if __name__=='__main__':main()
