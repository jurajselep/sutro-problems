from explore import w,prepare,render,score_4x4
from math import isqrt
from random import Random
import json,subprocess
ir=(w.parent/'candidate/best_4x4.ir').read_text();base=score_4x4(ir)
inp,ops,outs,live,stream=data=prepare(ir);rng=Random(636)
lines=subprocess.check_output([w/'windows'],input=stream,text=True,stderr=subprocess.DEVNULL).splitlines()
n=len(ops);d=max(inp+outs+[a for _,args in ops for a in args]);cost=lambda a:isqrt(a-1)+1
hits=0;full=0
for line in rng.sample(lines,55):
    target,chosen_l,chosen_r,*cycle=map(int,line.split());forward=dict(zip(cycle,cycle[1:]+cycle[:1]))
    pref=[0];enter=[];leave=[]
    for _,args in ops:
        pref.append(pref[-1]+sum(cost(forward.get(a,a))-cost(a) for a in args[1:]))
    for t,used in enumerate(live):
        hot=[a for a in cycle if a in used]
        scratch=0
        if len(hot)==len(cycle):
            scratch=cost(next(a for a in range(1,64) if a not in used and a not in cycle))
        enter.append(0 if t==0 else sum(cost(a) for a in hot)+scratch)
        leave.append(sum(cost(forward[a]) for a in hot)+scratch if t<n else sum(cost(forward.get(a,a))-cost(a) for a in outs))
    score=lambda l,r:enter[l]+pref[r]-pref[l]+leave[r]
    assert min(score(l,r) for r in range(1,n+1) for l in range(r))==target==score(chosen_l,chosen_r)
    for count in range(8):
        l=rng.randrange(n);r=rng.randrange(l+1,n+1)
        actual=score_4x4(render(data,l,r,cycle));assert actual==base+score(l,r)
        hits+=1;full+=int((l!=0 and all(a in live[l] for a in cycle)) or (r!=n and all(a in live[r] for a in cycle)))
res=dict(cycle_optima_bruteforced=55,windows_bruteforced=55*n*(n+1)//2,random_programs_verified=hits,programs_requiring_scratch=full)
(w/'validation.json').write_text(json.dumps(res)+'\n');print(res)
