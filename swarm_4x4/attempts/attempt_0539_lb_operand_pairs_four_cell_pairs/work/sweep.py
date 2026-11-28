"""Replay or adapt nonnegative capacity prices across the whole gap triangle."""
import argparse
import json
import subprocess
import numpy as np
from retiming import N,T,birth,end,reads,demands,ROOT,fixed_model,lp,price,original

def scan(prices):
    data = [f'{N} {T} {len(birth)}']
    data.extend(f'{b} {end[v]} {len(reads[v])}' for v,b in birth.items())
    data.append(' '.join(str(t) for t,_,_ in demands))
    for ps in prices:
        data.append(str(len(ps)))
        data.extend(f'{g} {t} {p}' for g,t,p in ps)
    raw = subprocess.check_output([ROOT/'pricing'],input='\n'.join(data),text=True)
    return np.fromstring(raw,dtype=np.int64,sep=' ').reshape(-1,4)

def main():
    p = argparse.ArgumentParser()
    p.add_argument('--iterations',type=int,default=0)
    p.add_argument('--prices',default='price.jsonl')
    p.add_argument('--out',default='bounds.txt')
    p.add_argument('--floors',type=int,nargs=2,default=[665,667])
    a = p.parse_args()
    path = ROOT/a.prices
    prices = [json.loads(line) for line in path.read_text().splitlines()]
    used = set()
    thresholds = [(f-1)*1000000 for f in a.floors]
    for step in range(a.iterations+1):
        arr = scan(prices)
        np.savetxt(ROOT/a.out,arr,fmt='%d')
        counts = [int((arr[:,col] <= threshold).sum()) for col,threshold in enumerate(thresholds,2)]
        print(len(prices),'prices, N',len(arr),'residual rows',counts,
              'minimum scaled bounds',np.min(arr[:,2:],axis=0),flush=True)
        if step == a.iterations or not any(counts):
            break
        col = 2 + (step % 2)
        for col in (col,5-col):
            floor = thresholds[col-2]
            pairs = ((int(i),int(j)) for i,j,b0,b1 in arr[np.argsort(arr[:,col],kind='stable')]
                     if (b0,b1)[col-2]<=floor)
            choice = next(((i,j) for i,j in pairs if (i,j,col) not in used),None)
            if choice is not None:
                break
        if choice is None:
            break
        used.add((*choice,col))
        model = fixed_model(*choice,['any','zero'][col-2])
        result = lp(model)
        print(choice,col,result.status,result.fun,flush=True)
        if result.status == 0:
            ps = price(model,result)
            prices.append(ps)
            with path.open('a') as f:
                print(json.dumps(ps),file=f)

if __name__=='__main__':
    main()
