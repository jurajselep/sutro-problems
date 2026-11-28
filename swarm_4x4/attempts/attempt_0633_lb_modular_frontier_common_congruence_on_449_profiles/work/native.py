"""Test exact integer equality consequences modulo prime powers on the cost-449 frontier."""
import gzip,json,sys,time
from pathlib import Path
import numpy as np
work=Path(__file__).resolve().parent
attempts=work.parents[1]
sys.path.insert(0,str(next(attempts.glob('attempt_0624*/work'))))
from low import inventory,model

def equality_matrix(record):
    rows=[];width=len(record['bounds'])
    for lo,hi,coeff in record['rows']:
        if lo is not None and lo==hi:
            row=[0]*(width+1)
            for j,a in dict(coeff).items():row[int(j)]=a
            row[-1]=lo;rows.append(row)
    for j,(lo,hi) in enumerate(record['bounds']):
        if lo==hi:
            row=[0]*(width+1);row[j]=1;row[-1]=lo;rows.append(row)
    return np.asarray(rows,dtype=np.int64)

def obstruction(matrix,prime,modulus,witness=False):
    a=matrix%modulus; factor=1; m=modulus
    w=np.eye(a.shape[0],dtype=np.int64) if witness else None
    while m>1 and a.shape[0]:
        nz=np.argwhere(a[:,:-1]%prime)
        if not len(nz):
            incompatible=np.flatnonzero(a[:,-1]%prime)
            if len(incompatible):
                index=int(incompatible[0]); divisor=factor*prime
                if not witness:return divisor
                coeff=w[index]%divisor
                result=coeff@matrix
                assert not (result[:-1]%divisor).any() and result[-1]%divisor
                return dict(divisor=divisor,weights=[[int(i),int(coeff[i])] for i in np.flatnonzero(coeff)])
            a//=prime;m//=prime;factor*=prime
            continue
        ri,c=map(int,nz[0])
        if ri:
            a[[0,ri]]=a[[ri,0]]
            if witness:w[[0,ri]]=w[[ri,0]]
        times=(a[1:,c]*pow(int(a[0,c]),-1,m))%m
        a=(a[1:]-times[:,None]*a[0])%m
        if witness:w=(w[1:]-times[:,None]*w[0])%modulus
    return None

assert obstruction(np.array([[2,2],[2,0]]),2,4,True)['divisor']==4
assert obstruction(np.array([[2,2],[4,4]]),2,8) is None
import ctypes
lib=ctypes.CDLL(str(work/'field.so'))
fn=lib.obstruct
fn.argtypes=[np.ctypeslib.ndpointer(dtype=np.int64,flags='C_CONTIGUOUS')]+[ctypes.c_int]*4
def native(a,p,m):return fn(a,*a.shape,p,m)
rng=np.random.default_rng(633)
for _ in range(150):
    a=rng.integers(-4,5,(9,8),dtype=np.int64)
    for p,m in [(2,4),(2,16),(3,9),(7,7)]:
        assert bool(native(a,p,m))==bool(obstruction(a,p,m))
start=time.perf_counter()
with gzip.open(next(attempts.glob('attempt_0615*/work/integer-models.jsonl.gz')),'rt') as src:
    records=list(map(json.loads,src))
for line in next(attempts.glob('attempt_0624*/work/low-45.jsonl')).read_text().splitlines():
    c=json.loads(line)['case'];W=inventory(c)
    if any(x.denominator!=1 for x in W):continue
    rows,box,_=model(c,W); records.append(dict(case=c,bounds=box,rows=rows))
matrices=[equality_matrix(r) for r in records]
setup=time.perf_counter()-start
queries=[(p,m) for p,ms in [(2,[2,4,8,16]),(3,[3,9]),(5,[5]),(7,[7])] for m in ms]
start=time.perf_counter();hits=[]
for i,matrix in enumerate(matrices):
    for prime,mod in queries:
        if native(matrix,prime,mod):hits.append((i,prime,mod))
elapsed=time.perf_counter()-start
print("native elapsed",elapsed,"hits",len(hits),flush=True)
witnesses=[]
for i,prime,mod in hits:
    cert=obstruction(matrices[i],prime,mod,True)
    witnesses.append(dict(case=records[i]['case'],modulus=mod,**cert))
N=len(records)*len(queries)
result=dict(profiles=len(records),queries=N,setup_seconds=setup,screen_seconds=elapsed,queries_per_second=N/elapsed,
            excluded_profiles=len({i for i,_,_ in hits}),witnesses=len(witnesses),
            hard_case_excluded=any(records[i]['case'][:4]==[36,51,0,1738] for i,_,_ in hits))
(work/'native-summary.json').write_text(json.dumps(result)+'\n')
(work/'native-witnesses.jsonl').write_text(''.join(json.dumps(w)+'\n' for w in witnesses))
print(result)
