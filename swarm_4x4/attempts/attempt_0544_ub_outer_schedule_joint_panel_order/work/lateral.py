from seam import *
from itertools import combinations

def packets():
    for p in identity:
        if ops[p].code not in ('mul','copy'):
            continue
        for f in sorted(users[p]):
            if f-p<=10:
                yield [p,f]
                for q in sorted(users[f]):
                    if q-p<=12:
                        yield [p,f,q]
                for q in sorted(users[p]-{f}):
                    if f<q<=p+12:
                        yield [p,f,q]

def proposals(width, mode):
    pool=[]
    for a,b in targets:
        for region in packets():
            r,R=region[0],region[-1]
            if a>=r or R>=b or (a in region or b in region):
                continue
            if mode=='advance' and R-a<=width:
                for start in range(max(0,a-width),a+2-len(region)):
                    positions=range(start,start+len(region))
                    pool.append((splice(identity,region,positions),region,(a,b),a+1))
            if mode=='delay' and b-r<=width:
                for start in range(b+1,min(len(ops)-len(region),b+width)+1):
                    positions=range(start,start+len(region))
                    pool.append((splice(identity,region,positions),region,(a,b),b+1))
    random.Random(544).shuffle(pool)
    yield from pool

if __name__=='__main__':
    n=int(sys.argv[2])
    scan(f'lateral-{sys.argv[1]}-{n}',proposals(n,sys.argv[1]),.8)
