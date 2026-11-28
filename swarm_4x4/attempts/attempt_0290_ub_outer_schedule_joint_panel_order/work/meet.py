"""Compose independently placed producer and consumer regions at the two ends."""
import argparse
from probe import *
from duals import prices, apply, intervals

def changes(order):
    left=next(i for i,g in enumerate(order) if i!=g)
    right=next(i for i in reversed(identity) if i!=order[i])+1
    return left,right

def combinations_by_target(width):
    pools=defaultdict(dict)
    for order, detail in trials():
        p,q=detail['target']
        group=p,q,detail['direction']
        old=pools[group].get(order)
        if not old or len(detail['region']) < len(old['region']):
            pools[group][order]=detail
    for (p,q,direction), entries in pools.items():
        if direction!=1 or (p,q,-1) not in pools:
            continue
        fronts=[]
        for side in (1,-1):
            opts=pools[p,q,side]
            chosen=sorted(opts,key=lambda o:(pressure(o),-opts[o]['gain'],o))[:width]
            fronts.append([(o,opts[o],changes(o)) for o in chosen])
        for ((a,lead,(la,ra)),(b,tail,(lb,rb))) in itertools.product(*fronts):
            if ra>lb:
                continue
            order=identity[:la]+a[la:ra]+identity[ra:lb]+b[lb:rb]+identity[rb:]
            cut=(ra+lb)//2
            incoming=set(lead['boundary']) | set(tail['boundary'])
            live={v for v in incoming if producer.get(v,-1)<cut<=max(uses[v])}
            region=set(lead['region'])|set(tail['region'])
            assert sum(i in region for i in (p,q))==2
            span=order.index(q)-order.index(p)
            yield order,dict(target=[p,q],region=sorted(region),regions=[lead,tail],
                             crossing=cut,separator=sorted(live),span=span,gain=q-p-span)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--width',type=int,default=40)
    ap.add_argument('--limit',type=int,default=6000)
    ap.add_argument('--cap',type=int,default=665)
    ap.add_argument('--label',default='meet')
    args=ap.parse_args()
    rng=random.Random(290)
    entries={}
    for order,detail in combinations_by_target(args.width):
        if order not in entries or entries[order]['gain']<detail['gain']:
            entries[order]=detail
    print('generated',len(entries),flush=True)
    bank=[prices(identity)]
    counts=Counter()
    best=(999,0)
    for i,order in enumerate(sorted(entries,key=lambda o:(pressure(o),-entries[o]['gain'],rng.random()))):
        if i>=args.limit:
            break
        b,e=intervals(order)
        if any(apply(order,b,e,cert)>args.cap for cert in bank):
            counts['transported dual']+=1
            continue
        cert=prices(order)
        floor=apply(order,b,e,cert)
        if floor>args.cap:
            counts['fresh dual']+=1
            if len(bank)>=12:
                bank.pop(1)
            bank.append(cert)
            continue
        detail=entries[order]
        score,ir=allocate(order,wide=True)
        counts[score]+=1
        if score is not None and (score,-detail['gain'])<best:
            best=score,-detail['gain']
            save(args.label,score,ir,order,detail)
            print('best',i,score,detail,flush=True)
        if i%250==249:
            print('progress',i+1,dict(counts),flush=True)
    print('counts',dict(counts),flush=True)

if __name__=='__main__':
    main()
