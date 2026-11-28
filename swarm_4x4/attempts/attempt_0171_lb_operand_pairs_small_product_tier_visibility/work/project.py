"""Replay both certified physical floors under a complete CP-SAT projection."""
import json,sys,time
from collections import Counter
from pathlib import Path
d=Path(__file__).resolve().parent
sys.path.insert(0,str(d.parents[2]/'scripts'))
from benchmark_joint_reserve import frontier_rows, row_hash
out=[]
for cap in (445,446,447,448):
    args=dict(rank_loss=True,rounded_covers=True,strict_incidence=True,frequent_surplus=True)
    old=frontier_rows(cap,**args)
    new=frontier_rows(cap,**args,small_product_visibility=True)
    extra=old-new
    assert new<=old and all(r[0]==0 and r[7]==38 for r in extra)
    out.append(dict(cap=cap,old=len(old),small_products=len(new),new_rows_sha256=row_hash(new),
                    old_rows_sha256=row_hash(old),eliminated=len(extra),
                    groups={str(k):v for k,v in sorted(Counter((r[0],r[7]) for r in new).items())},
                    **({'rows':sorted(new),'boundary':sorted(extra)} if cap==447 else {})))
(d/'project.json').write_text(json.dumps(out,indent=2)+'\n')
for r in out:print(r['cap'],r['old'],r['small_products'],r['new_rows_sha256'])
