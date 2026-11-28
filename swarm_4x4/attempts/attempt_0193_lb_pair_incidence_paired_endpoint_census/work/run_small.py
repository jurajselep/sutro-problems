from census import *
vs=json.loads((W/'cases.json').read_text())
small=[v for v in vs if v[:3] in ([37,48,0],[38,46,0])]
for v in small:
    st=time.monotonic()
    mode={}
    for paired in (False,True):
        s,w=solve(v,3,paired)
        mode[str(paired)]=dict(status=s,witness=w)
    print(json.dumps(dict(case=v,mode=mode,seconds=time.monotonic()-st)),flush=True)
