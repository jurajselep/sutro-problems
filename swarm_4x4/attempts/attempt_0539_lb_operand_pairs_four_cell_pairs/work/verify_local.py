"""Integer check of LP certificates for the relevant demands at gap pair (85,85)."""
import argparse
import json
import numpy as np
from retiming import fixed_model, lp, original, ROOT, SCALE, sparse

CASES = [
    ('first-slow', dict(mode='any',slow_at=(0,))),
    *((f'possible-cheap-at-{i+1}',dict(mode='zero',zero_at=(i,))) for i in (1,2,3)),
]

def multiplier(y):
    return np.rint(-y*SCALE).astype(np.int64)

def lower_bound(model, prices):
    costs, equalities, inequalities, _, _ = model
    lam = np.array(prices[0],dtype=np.int64)
    mu = np.array(prices[1],dtype=np.int64)
    assert len(lam)==len(inequalities) and len(mu)==len(equalities)
    assert np.min(lam)>=0 and max(np.abs(lam).max(),np.abs(mu).max())<10**9
    rows,rhs = zip(*inequalities)
    a = sparse(rows,len(costs))
    e = sparse([{i:1 for i in row} for row in equalities],len(costs))
    margin = SCALE*np.array(costs)+a.T@lam+e.T@mu
    value = int(np.minimum(margin,0).sum()-np.array(rhs)@lam-mu.sum())
    return -(-value//SCALE)

def main():
    p = argparse.ArgumentParser()
    p.add_argument('--generate',action='store_true')
    a = p.parse_args()
    file = ROOT/'local-certificate.json'
    saved = {} if a.generate else json.loads(file.read_text())
    achieved = {}
    for key,kwargs in CASES:
        model = fixed_model(*original,**kwargs)
        if a.generate:
            r = lp(model)
            assert r.status==0
            saved[key] = [multiplier(r.ineqlin.marginals).tolist(),
                          multiplier(r.eqlin.marginals).tolist()]
        achieved[key] = lower_bound(model,saved[key])
    assert all(value>665 for value in achieved.values())
    print(achieved)
    if a.generate:
        file.write_text(json.dumps(saved)+'\n')

if __name__=='__main__':
    main()
