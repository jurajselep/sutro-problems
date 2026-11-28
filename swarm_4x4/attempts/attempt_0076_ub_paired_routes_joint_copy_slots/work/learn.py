from scan import *
import random
from scipy.sparse import coo_matrix
from scipy.optimize import linprog

def price(p,rng,jitter=0):
    n,b,e,w,*_=ea.extract_liveness_and_cliques(p)
    m=len(p.ops)+1
    assert m<=226
    vr,vc=[],[]
    for v in range(n):
        for cut in range(b[v],e[v]):
            for t in range(6):
                vr.append(cut*7+t)
                vc.append(v*7+t)
    aub=coo_matrix((np.ones(len(vr)),(vr,vc)),shape=(m*7,n*7)).tocsc()
    aeq=coo_matrix((np.ones(n*7),(np.repeat(np.arange(n),7),np.arange(n*7))),shape=(n,n*7)).tocsc()
    obj=(np.array(w)[:,None]*np.arange(1,8)).ravel()
    if jitter:
        obj=obj+np.array([rng.random()*jitter for v in obj])
    res=linprog(obj,A_ub=aub,b_ub=np.tile([1,3,5,7,9,11,144],m),
                A_eq=aeq,b_eq=np.ones(n),method='highs')
    assert res.success,res.message
    return res.fun, np.rint(-res.ineqlin.marginals*1000).astype(int)

if __name__=='__main__':
    rng=random.Random(76)
    coarse=(W/'pool.duals').read_text().splitlines()[1:]
    paths=list(map(Path,sys.argv[2:]))
    duals=[]
    for p in paths:
        pg,_=ea.parse_ir_to_ssa(p.read_text())
        for jitter in (0,.003,.004):
            lp,d=price(pg,rng,jitter)
            print(p.name,jitter,lp,flush=True)
            duals.append(f'{len(pg.ops)} '+' '.join(map(str,d)))
    rows=list(dict.fromkeys(coarse+duals))
    (W/sys.argv[1]).write_text(str(len(rows))+'\n'+'\n'.join(rows)+'\n')
