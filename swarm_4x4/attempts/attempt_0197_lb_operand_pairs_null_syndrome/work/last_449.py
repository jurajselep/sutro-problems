import json
from star_model import W,test
for case in json.loads((W/'cap449_final.json').read_text()):
    for paired in (False,True):
        r=test(case,paired,False,60,3)
        print(json.dumps(r),flush=True)
        if r['status']=='INFEASIBLE': break
