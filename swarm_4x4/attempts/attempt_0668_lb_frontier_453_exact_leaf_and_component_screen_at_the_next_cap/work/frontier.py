"""Classify the current reader-counter frontier by the existing physical inequalities."""
from collections import Counter
from functools import lru_cache
from pathlib import Path
from time import perf_counter
import hashlib,json,subprocess,sys
w=Path(__file__).resolve().parent
sys.path.insert(0,str(next(w.parents[1].glob('attempt_0655*/work'))))
from scan import groups
scanner=w.parents[2]/'scripts/extremal-scan'
@lru_cache(None)
def endpoints(p,d,c):
    choices=[]
    # spent >= 480 + 2*B + c; all variables are natural.
    delta=4*d+8*p-480
    for b in range(2*c,(delta-c)//2+1):
        n=2*p-d-b
        if not 0<=n<=d:continue
        for z in range(min(d-n,(delta-2*b-c)//8)+1):
            for h in range(1+(delta-2*b-c-8*z)//2):
                for u in range(1+min(15-h,delta-2*b-c-8*z-2*h)):
                    fails=(d-n-z)*max(0,2-h);cap=(2+b)*u
                    spent=2*b+c+8*z+2*h+u
                    if fails>cap or spent==delta and u>0 and fails+c*(u-1)>cap:continue
                    choices.append((b,n,z,h,u))
    return choices
def run(cap):
    t=perf_counter();raw=subprocess.check_output([scanner,'joint-reserve','cases',str(cap),'--small-product-visibility'])
    native=perf_counter()-t;count=Counter();profile=Counter()
    samples={};start=perf_counter()
    for line in raw.splitlines():
        row=tuple(map(int,line.split()));c,n,n1,n4,m,q,t0,p,q1,e,r9,r16,r25,extra=row
        supply=4+n+m+extra;count['rows']+=1
        for d in groups(row):
            count['assignments']+=1
            if 1920+22*d+10*(p<=38)>30*supply+26*p or 1280+16*d+5*(p<=38)>20*supply+18*p:continue
            count['components']+=1;k=p,d,c
            if not endpoints(*k):continue
            count['leaf']+=1;profile[k]+=1;samples.setdefault(k,row)
    dur=perf_counter()-start
    data={'cap':cap,'row_sha256':hashlib.sha256(raw).hexdigest(),'counts':dict(count),'native_s':native,'screen_s':dur,'assignments_per_s':count['assignments']/dur,'profiles':[{'case':k,'assignments':n,'endpoint_parameters':endpoints(*k),'sample':samples[k]} for k,n in sorted(profile.items())]}
    (w/f'cap-{cap}.json').write_text(json.dumps(data)+'\n')
    print(cap,count,'groups',len(profile),'time',round(dur,3),flush=True)
if __name__=='__main__':
    for cap in map(int,sys.argv[1:]):run(cap)
