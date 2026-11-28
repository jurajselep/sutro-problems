from lateral_path import *
from cut_path import solve

def cases(size,width):
    seen=set()
    for a,b in targets:
        for p in packets():
            if not (a<p[0] and p[-1]<=a+width):
                continue
            for region in grow(p,min(b-2,a+width+1),max(0,a-width),size):
                if a in region:
                    continue
                p_key=tuple(p)
                key=a,p_key,tuple(region)
                if key in seen:
                    continue
                seen.add(key)
                # Pin a below its original gap. Require the connected packet
                # to cross that gap and let adjacent producers or consumers
                # weave on either side.
                limits={i:(max(0,i-width),min(b-3,i+width)) for i in region}
                limits.update({i:(max(0,a-width),a) for i in p})
                limits[a]=(a+1,min(a+size,b-3))
                yield region,(a,b),limits,p

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('cap',type=int)
    p.add_argument('size',type=int)
    p.add_argument('width',type=int)
    p.add_argument('--seconds',type=float,default=1)
    p.add_argument('--count',type=int,default=150)
    p.add_argument('--label',default='')
    args=p.parse_args()
    pool=list(cases(args.size,args.width))
    random.Random(544).shuffle(pool)
    pool.sort(key=lambda c:(abs(c[1][0]-24)>10,len(c[0])==len(c[3])))
    for j,(r,ab,limits,packet) in enumerate(pool[:args.count]):
        solve(f'flex-{args.label}{args.cap}-{args.size}-{args.width}-{j}',
              r,ab,limits,args.cap,args.seconds,passes=2)
