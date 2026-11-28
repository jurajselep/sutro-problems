"""Weave connected stage fans through the live partial-sum separator."""
import argparse

from seam import ops, deps, users, targets
from cut_path import solve

def output_suffix(i):
    region = {i}
    for j in range(i+1,len(ops)):
        if ops[j].code == 'add' and deps[j] & region:
            region.add(j)
    return region

def fan(stage):
    products = [i for i in sorted(users[stage]) if ops[i].code == 'mul']
    return {stage} | set().union(*(output_suffix(i) for i in products))

def build(kind):
    for a,b in [(74,107),(68,126),(58,136),(55,130),(62,134),
                (21,84),(24,89),(27,93),(30,81),(36,74),(42,68),(52,133)]:
        peer, = deps[b]-{a}
        if ops[peer].code=='add':
            direct = next((p for p in sorted(deps[peer],reverse=True)
                           if any(ops[s].code=='copy' for s in deps[p])),None)
        else:
            direct = peer
        if direct is None:
            continue
        stages = sorted(s for s in deps[direct] if ops[s].code=='copy')
        for stage in stages:
            if kind in ('fan','cross'):
                region = fan(stage)
            elif kind == 'fork':
                region = {stage} | output_suffix(direct)
                for neighbor in sorted(users[stage]-{direct}):
                    if ops[neighbor].code=='mul':
                        yield a,b,stage,region|output_suffix(neighbor),neighbor, None
                continue
            else:
                region = fan(stage) | set(stages)
            if b not in region:
                continue
            if kind == 'cross':
                if len(stages)==2:
                    s,t=stages
                    yield a,b,stage,region|{s,t},0,(s,t)
                    yield a,b,stage,region|{s,t},0,(t,s)
            else:
                yield a,b,stage,region,0,None

def main():
    p = argparse.ArgumentParser()
    p.add_argument('kind',choices=('fan','fork','cross','coupled'))
    p.add_argument('--cap',type=int,default=664)
    p.add_argument('--seconds',type=float,default=3)
    p.add_argument('--only',nargs='*',type=int)
    args = p.parse_args()
    for a,b,s,region,label,branch in build(args.kind):
        if args.only and b not in args.only:
            continue
        # Constrain the closing sum to cross a cut toward its producer.
        limit = {b:(max(a+1,min(region)-8),b-1)}
        case = f'{args.kind}-{a}-{b}-{s}-{label}'
        if branch:
            case += f'-{branch[0]}'
        solve(case,sorted(region),(a,b),limit,args.cap,args.seconds,branch)

if __name__=='__main__':
    main()
