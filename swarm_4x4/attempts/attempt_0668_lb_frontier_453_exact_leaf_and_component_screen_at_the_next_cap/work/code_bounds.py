"""A length-nine shortening suffices to couple operand multiplicity and distinct directions."""
from itertools import combinations_with_replacement
from collections import Counter
from math import comb
from pathlib import Path
import json,time
w=Path(__file__).resolve().parent
start=time.perf_counter()
cache={}
def catalogue(k,limit):
    # A nonzero residual projection has an integer multiplicity. Zero columns can be discarded.
    # Minimize distinct types subject to distance four. All 2^k-1 words are tested.
    entries=[];tried=0
    for n in range(1,limit+1):
        viable=[]
        for cols in combinations_with_replacement(range(1,1<<k),n):
            tried+=1
            if all(sum((f&col).bit_count()%2 for col in cols)>=4 for f in range(1,1<<k)):
                viable.append(len(set(cols)))
        if viable:entries.append((n,min(viable)))
    return entries,tried
table={};total=0
for k,limit in [(1,8),(2,10),(3,10)]:
    entries,tests=catalogue(k,limit);total+=tests;table[k]=entries
def local(s,n,hamming=True):
    if s==0:return 0
    if n<4 or (s>=2 and n<s+4):return 100
    if hamming and 2**s*n>2**(n-1):return 100
    u=s
    # Shortening on s-k independent columns leaves k dimensions, at most n-s+k slots,
    # and at most u-s+k distinct nonzero projected columns.
    for k,opts in table.items():
        if k>s:continue
        m=n-s+k
        valid=[minimum for m2,minimum in opts if m2<=m]
        if m>max(n2 for n2,_ in opts):continue
        if not valid:return 100
        u=max(u,s-k+min(valid))
    if hamming:
        # Shorten on the repeated nonzero column types. At most n-u types are
        # repeated. The shortened code uses only the remaining singleton columns.
        # Puncture once, then pack disjoint binary radius-one balls.
        while u<=n:
            r=min(u,n-u)
            if s<=r or (1<<(s-r))*(u-r) <= (1<<max(0,u-r-1)):break
            u+=1
        if u>n:return 100
    return u
def class_dp(p,d,kmin,fmax,hamming):
    # Include the auxiliary class. A nonempty auxiliary class satisfies the same code-distance
    # theorem, but does not count as a guaranteed frequent singleton or a retained component.
    Kmax=(2*p-32+fmax)//4
    best=100;arg=None
    for k in range(kmin,Kmax+1):
        # K kept classes need 32+4K−fmax ports before charging redundancy of the auxiliary.
        slack=2*p-32-4*k+fmax
        dp={(0,0,0):(0,[])}
        for group in range(k+1):
            aux=group==k;new={}
            for (dim,ones,sp),(distinct,path) in dp.items():
                for s in range(0 if aux else 1,33-dim):
                    added=int(not aux and s==1)
                    if ones+added>fmax:continue
                    for extra in range(slack-sp+1):
                        n=s+(0 if aux else 4-added)+extra
                        u=local(s,n,hamming)
                        if u>=100:continue
                        key=dim+s,ones+added,sp+extra;val=distinct+u
                        if key not in new or new[key][0]>val:new[key]=(val,path+[(s,n,u)])
            dp=new
        for (dim,ones,sp),(value,path) in dp.items():
            if dim==32 and sum(n for s,n,u in path)<=2*p and value<best:best=value;arg=path
    return best,arg
tests={}
for p,d,k,fmax in ((38,46,11,0),(39,46,12,2),(40,44,12,2)):
    for use in (False,True):
        result,path=class_dp(p,d,k,fmax,use)
        tests[str((p,d,k,fmax,use))]=(result,path)
print(json.dumps({'finite_catalogue':table,'vectors_tested':total,'distinct_minima':tests,'seconds':time.perf_counter()-start}))
