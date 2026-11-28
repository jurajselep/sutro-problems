"""Keep the coded component's physical singleton count when invoking the endpoint budget."""
from frontier import *
from collections import Counter
def main(cap):
    raw=subprocess.check_output([scanner,'joint-reserve','cases',str(cap),'--small-product-visibility'])
    compare=Counter();res=Counter();samples={};t=perf_counter()
    for line in raw.splitlines():
        row=tuple(map(int,line.split()));c,n,n1,n4,m,q,t0,p,q1,e,r9,r16,r25,extra=row
        supply=4+n+m+extra
        for d in groups(row):
            if 1920+22*d+10*(p<=38)>30*supply+26*p or 1280+16*d+5*(p<=38)>20*supply+18*p:continue
            k=max(0,d+32-supply)
            f=max(c,32+4*k-2*p,3*k-p)
            if not endpoints(p,d,c):continue
            compare['old']+=1
            # In addition to the endpoint lower bound, the frequent direction theorem applies to
            # the partition-derived frequent set itself.
            if not endpoints(p,d,f):continue
            if 480+5*f>4*d+8*p:continue
            if (p<=38 or 4*p<152+3*f+(f+3)//4) and 485+5*f>4*d+8*p:continue
            if not any(32+2*d+mix<=fmax+2*(4+m+n+min(extra,(1<<mix)-1))
                       for fmax in range(f,33) if endpoints(p,d,fmax) and 480+5*fmax<=4*d+8*p
                       for mix in range(n+1)):continue
            compare['shared']+=1;key=p,d,f;res[key]+=1;samples.setdefault(key,row)
    out={'cap':cap,'counts':dict(compare),'seconds':perf_counter()-t,'physical':[{'key':k,'assignments':v,'sample':samples[k]} for k,v in sorted(res.items())]}
    (w/f'shared-{cap}.json').write_text(json.dumps(out)+'\n');print(cap,compare,len(res))
if __name__=='__main__':main(int(sys.argv[1]))
