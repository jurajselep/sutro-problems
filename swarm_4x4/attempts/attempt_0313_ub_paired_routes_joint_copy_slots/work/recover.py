"""Reprice near misses to measure an actual optimum or produce a tied program."""
import argparse
from collections import Counter
import numpy as np
from budget_master import SCALE, enumerate_routes, solve
from search_scipy import Model, W, search
from semantic_scout import shape, Trace, Transport


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('log')
    parser.add_argument('--cap',type=int,default=665)
    parser.add_argument('--num',type=int,default=15)
    parser.add_argument('--widen',action='store_true')
    args=parser.parse_args()
    replay=[]
    for line in (W/args.log).read_text().splitlines():
        row=line.split()
        if row and row[0]=='replay':
            replay.append((int(row[2]),row[1]))
    seen=set()
    for score,tag in sorted(replay)[:args.num]:
        seed=W/f'{tag}_baseline.ir'
        label=f'recover_{args.cap}_{tag}'+('_wide' if args.widen else '')
        extra=shape(seed)
        old=Model(seed,extra)
        dual=np.load(W/f'{tag}_dual.npy')
        if args.widen:
            order=Trace(seed).order
            guide=Transport(old,order,dual)
            # Give the affected previous-layer and capture cuts three slots.
            extras=Counter()
            for i in range(113):
                extras[i]=3 if 48<=i<=103 else (1+(i>=63))
            extra=extras
        model=Model(seed,extra)
        if args.widen:
            dual=guide.move(model,order,.5)
        if label in seen:
            continue
        seen.add(label)
        print('recover',label,score/SCALE,flush=True)
        width=7 if args.widen else 3
        bound,objective,emitted=search(seed,extra,width,100,label,warm=dual,cutoff=args.cap)
        if bound>args.cap+1e-6:
            continue
        saved=W/f'{label}_dual.npy'
        num,ready,trunc=enumerate_routes(model,np.load(saved) if saved.exists() else dual,width,args.cap,6000)
        print('menu',label,num,SCALE,ready,trunc,len(model.columns),flush=True)
        if ready and solve(model,args.cap,10,label,focus=(29,30),minimize_copies=True):
            break


if __name__=='__main__':
    main()
