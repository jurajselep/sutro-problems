from census import *
for line in (W/'integer.jsonl').read_text().splitlines():
    q=json.loads(line)
    if q['status']=='INFEASIBLE':continue
    v=q['case'];start=time.monotonic()
    status,w=solve(v,5,True)
    print(json.dumps(dict(case=v,status=status,witness=w,seconds=time.monotonic()-start)),flush=True)
