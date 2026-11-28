from frontier import *
from code_bounds import class_dp
from functools import lru_cache
cache=lru_cache(None)(lambda p,k,f:class_dp(p,0,k,f,True)[0])
def main(cap):
    raw=subprocess.check_output([scanner,'joint-reserve','cases',str(cap),'--small-product-visibility'])
    prior=Counter();kept=Counter();physical=[];t=perf_counter()
    for line in raw.splitlines():
        row=tuple(map(int,line.split()));c,n,n1,n4,m,q,t0,p,q1,e,r9,r16,r25,extra=row;supply=4+n+m+extra
        for d in groups(row):
            if 1920+22*d+10*(p<=38)>30*supply+26*p or 1280+16*d+5*(p<=38)>20*supply+18*p:continue
            k=max(0,d+32-supply)
            f=max((f for f in range(33) if 480+5*f<=4*d+8*p and (p>38 and 4*p>=152+3*f+(f+3)//4 or 485+5*f<=4*d+8*p)),default=-1)
            prior[p,d]+=1
            if f<0:continue
            lower=cache(p,k,f)
            if lower<=d:
                kept[p,d]+=1;physical.append({'p':p,'d':d,'fmax':f,'kept':k,'minimum':lower,'row':row})
    res={'cap':cap,'before':sum(prior.values()),'surviving':len(physical),'groups':[(k,v) for k,v in kept.items()],'cache_keys':cache.cache_info().currsize,'seconds':perf_counter()-t,'witnesses':physical}
    (w/f'codes-{cap}.json').write_text(json.dumps(res)+'\n')
    print(cap,res['before'],res['surviving'],res['groups'],res['seconds'])
if __name__=='__main__':
    for cap in map(int,sys.argv[1:]):main(cap)
