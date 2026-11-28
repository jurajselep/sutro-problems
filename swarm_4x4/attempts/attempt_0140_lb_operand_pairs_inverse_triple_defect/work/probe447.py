"""Frozen scalar research probe following #144's exact Visible definition; conditional thresholds."""
from collections import Counter
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
from subprocess import check_output
from time import perf_counter

work=Path(__file__).resolve().parent
scanner=work.parents[2]/"scripts/extremal-scan"
columns="c n0 n1 n4 m4 q4 t0 P q1 e4 r9 r16 r25 cancellations".split()

def visible(p,c):
    return p<=38 or 4*p<32+(120+c+(c+3)//4)+2*c

def lower(p,c,k):
    return max(121 if p<40 else 120, ((k if visible(p,c) else 480)+5*c+3)//4)

@cache
def minimal(c,p,k):
    h=lower(p,c,k)
    z=min(32-j+2*max(h,lower(p,j,k)) for j in range(33))
    return h,z

def limits(row):
    c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25,d=row
    # Returns upper bounds on H=D+2P, and Z=2H+32-clean. Creation's disjunction
    # is strict in its main alternative if the secondary alternative cannot pay.
    hcaps,zcaps={},{}
    for s,b in [(4,m4+4),(9,r9+c-22)]:
        hcaps['combined'+str(s)]=(n0+b+32+2*d+4*p)//2
        hcaps['paired'+str(s)]=b+n1+d+2*p
        y=t0+b+32+2*p-64
        alternate=n0+b+32+4*p
        hcaps['creation'+str(s)]=min(y//2,max((y-1)//2,alternate//2))
        zcaps['hall'+str(s)]=2*(b+n0+d)+4*p
        zcaps['copy'+str(s)]=t0+n0+2*b+2*p-64
    return hcaps,zcaps

def enumerate_distinct(c,p,k,Hmax,Zmax):
    # Use one actual distinct cardinality and one clean cardinality. The clean
    # basis lemma provides an integer count up to 32, independently of c.
    out={}
    for h in range(max(32+2*p,lower(p,c,k)),min(Hmax,4*p)+1):
        clean=[j for j in range(33) if h>=lower(p,j,k) and 32-j+2*h<=Zmax]
        if clean:out[h-2*p]=[min(clean),max(clean)]
    return out

def solve(cap):
    start=perf_counter()
    source=check_output([scanner,'joint-reserve','cases',str(cap),'--strict-incidence'])
    scanned=perf_counter()
    by_k={k:[0,0] for k in range(485,490)}
    details=[]
    for line in source.splitlines():
        row=list(map(int,line.split()))
        c,p,r25=row[0],row[7],row[12]
        hs,zs=limits(row)
        hmax,zmax=min(hs.values()),min(zs.values())
        for k,cts in by_k.items():
            h,z=minimal(c,p,k)
            if h>hmax or z>zmax:continue
            cts[0]+=1
            cts[1]+=r25>=11
            if cap==447 and k==485:
                ds=enumerate_distinct(c,p,k,hmax,zmax)
                assert ds
                passes=[m for m in range(485,521) if lower(p,c,m)<=hmax and minimal(c,p,m)[1]<=zmax]
                details.append({'row':row,'visible':visible(p,c),'distinct_to_clean_range':ds,
                    'largest_K_through_520':max(passes), 'Hmax':hmax,'Zmax':zmax,
                    'tightest_H_sources':[l for l,v in hs.items() if v==hmax],
                    'tightest_Z_sources':[l for l,v in zs.items() if v==zmax]})
    elapsed=perf_counter()-scanned
    return {'cap':cap,'raw_rows':len(source.splitlines()),'source_cases_sha256':sha256(source).hexdigest(),
        'scanner_seconds':scanned-start,'projection_seconds':elapsed,'threshold_counts':by_k,
        **({'survivors':details} if cap==447 else {})}

if __name__=='__main__':
    result={'columns':columns,'tested_R25_floors':[10,11],'production_certificate_K':485,
      'scanner_sha256':sha256(scanner.read_bytes()).hexdigest(),'caps':[solve(n) for n in (446,447,448,449)]}
    (work/'frontier447.json').write_text(json.dumps(result,indent=2)+'\n')
    for cap in result['caps']:
        print(cap['cap'],cap['raw_rows'],cap['threshold_counts'],round(cap['scanner_seconds'],3),round(cap['projection_seconds'],3))
        if cap['cap']==447:
            print('c,P,Dmin,Dmax,largest_K_through_520,R25,rows')
            print(Counter((x['row'][0],x['row'][7],min(x['distinct_to_clean_range']),max(x['distinct_to_clean_range']),x['largest_K_through_520'],x['row'][12]) for x in cap['survivors']))
