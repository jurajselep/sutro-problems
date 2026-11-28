"""Spend the remaining price solves across sources and nearby cost bands."""
import ast
from collections import Counter, defaultdict
import os
from pathlib import Path
import random
import sys
from concurrent.futures import ProcessPoolExecutor

from search import W,A,ea,search,menu
from batch import examine

def job(x):
    i,path = x
    print("diverse_seed",i,path,flush=True)
    try:
        ans = search(path,menu(path,"all"),2,80,f"diverse_{i:03}",cutoff=664)
        return i,ans
    except (ValueError, AssertionError) as err:
        print("diverse_error",i,repr(err),flush=True)
        return i,None

def main():
    rng=random.Random(87)
    paths=[]
    patterns=[("0088","*.ir"),("0079","*.ir"),("0076","*665.ir"),
              ("0075","*.ir"),("0069","*.ir"),("0071","*.ir")]
    for src,pattern in patterns:
        srcpaths=list(next(A.glob(f"attempt_{src}*/work")).glob(pattern))
        rng.shuffle(srcpaths)
        paths.extend((src,p) for p in srcpaths[:450])
    buckets=defaultdict(list)
    seen=set()
    for src,path in paths:
        try:
            row=examine(path)
        except (ValueError,AssertionError,KeyError,IndexError):
            continue
        if not row:
            continue
        score,key=row
        if score>667 or len(key)!=112 or key in seen:
            continue
        seen.add(key)
        buckets[src,score].append(path)
    print("diverse_buckets",dict((k,len(v)) for k,v in buckets.items()),flush=True)
    plan=[]
    for k,values in buckets.items():
        plan.extend(values[:(12 if k[1]==665 else 6)])
    rng.shuffle(plan)
    with ProcessPoolExecutor(max_workers=2) as executor:
        for i,outcome in executor.map(job,enumerate(plan)):
            print("diverse_done",i,outcome,flush=True)
            if outcome and outcome[-1]<665:
                executor.shutdown(wait=False,cancel_futures=True)
                break
if __name__=="__main__":
    main()
