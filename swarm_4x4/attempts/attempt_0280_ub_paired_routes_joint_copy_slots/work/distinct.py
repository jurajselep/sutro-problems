"""Price and exactly color separated chains that read all three distinct tiers."""
import argparse
from collections import Counter
from itertools import product
from pathlib import Path
import random
import time

from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import coo_matrix

from triple import Screen, SCALE, ea, input_routes, np, rebuild, describe
from paired_price import priced_routes

HERE = Path(__file__).resolve().parent
TIERS = 8


def distinct_price(screen, root, part, gaps):
    """Each member need only consider its cheapest three tiers."""
    reads = np.array([i for i,_ in screen.uses[root]])
    charges = []
    for k in range(3):
        assigned = reads[np.equal(part,k)]
        start = gaps[:,k-1] if k else np.zeros(len(gaps),dtype=int)
        finish = np.maximum(max(assigned)+1,gaps[:,k]) if k<2 else int(max(assigned))+1
        charge = np.stack([pref[finish] - pref[start] for pref in screen.prefixes],axis=1)
        charge += (len(assigned)+int(k<2))*SCALE*screen.tier
        winner = np.argpartition(charge, 2, axis=2)[:,:,:3]
        charges.append((winner,np.take_along_axis(charge,winner,axis=2)))
    best = np.full(charges[0][0].shape[:2],10**12,dtype=np.int64)
    for i,j,k in product(range(3),repeat=3):
        (a,x),(b,y),(c,z) = [(ids[:,:,idx],vals[:,:,idx]) for (ids,vals),idx in zip(charges,(i,j,k))]
        np.minimum(best,np.where((a!=b)&(a!=c)&(b!=c),x+y+z,10**12),out=best)
    return (best + np.array(screen.offsets) - np.stack(screen.fixed)[:,root]).max(axis=1)


def color(program, root, cap):
    """Assign tiers with exact clique capacity and pairwise distinct route tiers."""
    n, birth, end, reads, cliques, _ = ea.extract_liveness_and_cliques(program)
    _, copies, _ = input_routes(program)
    chain = [root,*(program.ops[i].dest for i in copies[root])]
    rows, cols, limits = [], [], []
    for group, distinct in [(c,False) for c in cliques]+[(chain,True)]:
        for tier in range(TIERS):
            limit = 1 if distinct else 2*tier+1
            if len(group)>limit:
                rows.extend([len(limits)]*len(group))
                cols.extend(v*TIERS+tier for v in group)
                limits.append(limit)
    obj = (np.asarray(reads)[:,None]*np.arange(1,TIERS+1)).ravel()
    ub = coo_matrix((np.ones(len(rows)),(rows,cols)),shape=(len(limits),len(obj))).tocsc()
    eq = coo_matrix((np.ones(len(obj)),(np.repeat(np.arange(n),TIERS),np.arange(len(obj)))),
                    shape=(n,len(obj))).tocsc()
    lp = linprog(obj,A_ub=ub,b_ub=limits,A_eq=eq,b_eq=np.ones(n),bounds=(0,1),method='highs')
    if not lp.success or lp.fun > cap+1e-6:
        return None,'cutoff' if lp.success else 'LP error'
    if np.max(np.abs(lp.x-np.rint(lp.x)))>1e-6:
        sol = milp(obj,integrality=np.ones(len(obj)),bounds=Bounds(0,1),
            constraints=[LinearConstraint(eq,1,1),LinearConstraint(ub,0,limits),
                         LinearConstraint(obj,0,cap)],
            options={'time_limit':1.0,'mip_rel_gap':0.0})
        if sol.x is None:
            return None,'infeasible' if sol.status==2 else 'unresolved'
    else:
        sol = lp
    assigned = np.argmax(sol.x.reshape(n,TIERS),axis=1) + 1
    cost = int(assigned @ reads)
    assert len({assigned[v] for v in chain})==3 and cost<=cap
    addr = ea.color_tiers_fast(n,birth,end,reads,assigned.tolist())
    return (addr,cost,sol.success),'witness'


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--cap',type=int,default=668)
    p.add_argument('--seconds',type=float,default=110)
    p.add_argument('--limit',type=int,default=3500)
    args = p.parse_args()
    start = time.monotonic()
    base,_ = ea.parse_ir_to_ssa((HERE/'control.ir').read_text())
    screen = Screen(base,TIERS)
    choices = []
    scanned = 0
    for r in range(32):
        for part,gaps,cost in priced_routes(screen,r,2,'all-served',140):
            scanned += len(gaps)
            gaps = gaps[(cost + screen.offsets <= args.cap*SCALE).all(axis=1)]
            if not len(gaps):
                continue
            bound = distinct_price(screen,r,part,gaps)
            for i in np.flatnonzero(bound<=args.cap*SCALE):
                a,b = map(int,gaps[i])
                if any(op.code!='copy' for op in base.ops[a:b]):
                    choices.append((int(bound[i]),r,(a,b),part))
    print('scanned',scanned,'survivors with distinct-tier floor',len(choices),flush=True)
    rng = random.Random(280)
    rng.shuffle(choices)
    choices.sort(key=lambda row:row[0])
    seen = set()
    cap = args.cap
    count = Counter()
    for low,r,gaps,part in choices:
        if len(seen)>=args.limit or low>cap*SCALE or time.monotonic()-start>args.seconds:
            break
        q = rebuild(base,{r:(gaps,part)})
        key = tuple(q.ops)
        if key in seen:
            continue
        seen.add(key)
        found,status = color(q,r,cap)
        count[status]+=1
        if len(seen)%500==0:
            print('progress',len(seen),cap,dict(count),flush=True)
        if not found:
            continue
        addr,cost,exact = found
        assert cost*SCALE>=low
        ir = ea.emit_ir_from_ssa(q,addr)
        assert ea.verify_and_score_ir(ir)==cost
        print('witness',r,gaps,describe(q,addr,r),'score',cost,'exact',exact,flush=True)
        (HERE/f'distinct_{cost}.ir').write_text(ir)
        cap = cost-1
    print('summary',len(seen),dict(count),'seconds',round(time.monotonic()-start,2),flush=True)


if __name__ == '__main__':
    main()
