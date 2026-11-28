from frontier import *
from collections import Counter
from itertools import product
old=next(w.parents[1].glob('attempt_0613*/work'))
import runpy
apply_profile=runpy.run_path(str(old/'frontier.py'))['profiles']
old_catalog=next(w.parents[1].glob('attempt_0590*/work/named449.jsonl'))
prior={tuple(e['profile']):len(e['remaining']) for e in map(json.loads,old_catalog.read_text().splitlines())}
@lru_cache(None)
def table(p,d,c):return list(apply_profile(p,c,d))
def run(cap):
    raw=subprocess.check_output([scanner,'joint-reserve','cases',str(cap),'--small-product-visibility'])
    triples=Counter();profiles=Counter();cnt=Counter();samples={};witnesses=[];t=perf_counter()
    for line in raw.splitlines():
        row=tuple(map(int,line.split()));c,n,n1,n4,m,q,t0,p,q1,e,r9,r16,r25,extra=row
        supply=4+n+m+extra
        for d in groups(row):
            if 1920+22*d+10*(p<=38)>30*supply+26*p or 1280+16*d+5*(p<=38)>20*supply+18*p:continue
            cnt['component']+=1
            if d+2*p<121 or 121+c>4+m+n1+extra+2*p:continue
            k=max(0,d+32-supply)
            rf=max(c,32+4*k-2*p,3*k-p)
            admiss=[]
            for f in range(rf,33):
                if 480+5*f>4*d+8*p or 484+4*f>4*d+8*p:continue
                if (p<=38 or 4*p<152+3*f+(f+3)//4) and 485+5*f>4*d+8*p:continue
                # The universal incidence, paid-placement and creation inequalities use
                # the chosen frequent set f. The nine-tier capacity still uses the original c.
                H=max(121+f,120+f+(f+3)//4)
                if p<=38 or 4*p<152+3*f+(f+3)//4:H=max(H,122+f+f//4)
                m9=r9+c-31
                if d+2*p<H:continue
                ok=True
                for tier,ms in [(4,m),(9,m9)]:
                    if 2*H>n+ms+32+tier+2*extra+4*p or H>tier+ms+n1+extra+2*p:ok=False
                    if 32+2*H>f+2*(tier+ms+n+extra)+4*p:ok=False
                    if 96+2*H>f+t0+n+2*(ms+tier)+2*p:ok=False
                    if 64+2*H>t0+ms+tier+2*p+32:ok=False
                    if 64+2*H==t0+ms+tier+2*p+32 and 2*H>n+ms+32+tier+4*p:ok=False
                if not ok:continue
                if not any(32+2*d+mix<=f+2*(4+m+n+min(extra,(1<<mix)-1)) for mix in range(n+1)):continue
                admiss.extend(table(p,d,f))
            if not admiss:continue
            cnt['structural']+=1;witnesses.append([row,d,k,rf,sorted(set(x[1] for x in admiss))])
            for key in set(admiss):profiles[key]+=1
            k=(p,d,rf);triples[k]+=1;samples.setdefault(k,row)
    (w/'witnesses.json').write_text(json.dumps(witnesses)+'\n')
    data={'counts':dict(cnt),'seconds':perf_counter()-t,'triples':[{'key':k,'assignments':v} for k,v in sorted(triples.items())],'profiles':[{'key':k,'assignments':v,'previous_named_survivors':prior.get(k)} for k,v in sorted(profiles.items())]}
    (w/f'coupled-{cap}.json').write_text(json.dumps(data)+'\n')
    print(cnt,len(triples),len(profiles),Counter('prior' if k in prior else 'new' for k in profiles))
if __name__=='__main__':run(int(sys.argv[1]))
