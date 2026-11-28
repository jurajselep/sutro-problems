"""Replay every archived branch certificate with Python's integer arithmetic only."""
from pathlib import Path
from collections import Counter
import json,gzip
w=Path(__file__).resolve().parent
def key(case):return tuple(case[:-1])+tuple(case[-1])
def check(rows,bounds,token):
    if 'cut' in token:
        assert set(token)=={'cut'} and token['cut']
        coeff=Counter();lower=0
        for i,weight in token['cut']:
            assert type(i) is int and 0<=i<len(rows) and type(weight) is int and weight
            lo,hi,entries=rows[i];rhs=lo if weight>0 else hi
            assert rhs is not None
            lower+=rhs*weight
            for j,val in entries:coeff[j]+=val*weight
        upper=sum(val*bounds[j][1 if val>0 else 0] for j,val in coeff.items())
        if lower<=upper:raise ValueError('invalid separating inequality')
        return 1,0
    assert set(token)=={'split','children'} and len(token['children'])==2
    j,p=token['split'];assert type(j) is int and 0<=j<len(bounds) and type(p) is int
    lo,hi=bounds[j];assert lo<=p<hi
    totals=[0,1]
    for bb,child in zip(([lo,p],[p+1,hi]),token['children']):
        bounds[j]=bb
        a,b=check(rows,bounds,child);totals[0]+=a;totals[1]+=b
    bounds[j]=[lo,hi]
    return totals
def main():
    with gzip.open(w/'integer-models.jsonl.gz','rt') as inp:models={key(r['case']):r for r in map(json.loads,inp)}
    assert len(models)==58
    solved={};nleaf=0;nsplits=0
    for path in sorted(w.glob('proofs-*.jsonl')):
        for r in map(json.loads,path.read_text().splitlines()):
            k=key(r['case']);model=models[k]
            count,branches=check(model['rows'],model['bounds'],r['proof'])
            nleaf+=count;nsplits+=branches
            assert k not in solved
            solved[k]=True
    out=dict(models=len(models),certified=len(solved),leaf_certificates=nleaf,integer_splits=nsplits,
        remaining=[r['case'] for k,r in models.items() if k not in solved])
    (w/'verified.json').write_text(json.dumps(out,indent=1)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k!='remaining'}))
if __name__=='__main__':main()
