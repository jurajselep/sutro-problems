from pathlib import Path
from collections import Counter
import sys,json
w=Path(__file__).resolve().parent;attempts=w.parents[1];prior=next(attempts.glob('attempt_0639*/work'));sys.path.insert(0,str(prior))
from encode import inventory,model
case=[36,51,0,1738,0,0,30,21,[]]
rows,box,roles=model(case,inventory(case),False)
N=len(roles['N']);E=len(roles['E'])
cats={'leaf_total':range(0,1),'pair_total':range(1,2),'edge_total':range(2,3),'line_counts':range(3,3+N),'label_stubs':range(3+N,3+N+E),'line_inventory':range(3+N+E,3+N+E+30,2),'edge_inventory':range(4+N+E,3+N+E+30,2),'selector_ranks':range(3+N+E+30,3+N+E+45),'tag_checksums':range(3+N+E+45,3+N+E+61)}
assert set(range(len(rows)))=={i for r in cats.values() for i in r}
if __name__=='__main__':
    selected=set(json.loads((prior/'reduced-rows.json').read_text()))
    counts={name:[len(set(rs)&selected),len(rs)] for name,rs in cats.items()}
    print('variables', {k:len(v) for k,v in roles.items()});print(counts)
    (w/'row-families.json').write_text(json.dumps(counts)+'\n')
