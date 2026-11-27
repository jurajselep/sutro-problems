"""Enumerate paired arithmetic orders and price complete input-copy plans together."""
import itertools as it
import json
import os
from pathlib import Path
import random
import sys
from collections import defaultdict
from multiprocessing import Pool

os.environ["OPENBLAS_NUM_THREADS"] = "1"
os.environ["OMP_NUM_THREADS"] = "1"
W = Path(__file__).resolve().parent
P = next(W.parent.parent.glob("attempt_0029*/work"))
sys.path.insert(0, str(P))
from frontier import Seed, ea
import numpy as np
from scipy.sparse import coo_matrix, vstack
from scipy.optimize import linprog, milp, LinearConstraint, Bounds

K = 7
CAP = np.arange(1, 2*K, 2)
INC = Seed((W/"incumbent.ir").read_text())
sources = {o.dest: tuple(INC.roots[s] for s in o.srcs)
           for o in INC.pg.ops if o.code == 'mul'}
owners = {m: out for out,(ms,_,_) in INC.parts.items() for m in ms}

def timeline(pair, slots, trees, style, hold):
    ms = set(pair)
    outs = [owners[m] for m in pair]
    dropped = ms | {a for out in outs for a in INC.parts[out][1]}
    pos = {o.dest: 100*o.dest for o in INC.pg.ops}
    for m, (gap, offset) in zip(pair, slots):
        pos[m] = 100*gap+offset
    ops = [o for o in INC.pg.ops if o.code != 'copy' and o.dest not in dropped]
    ops.extend(INC.ops[m] for m in pair)
    for q,(out,tree) in enumerate(zip(outs,trees)):
        muls, adds, _ = INC.parts[out]
        if tree < 0:
            nodes = [INC.ops[a] for a in adds]
        else:
            vals = muls+adds
            nodes = [ea.SSAOp('add',a,(vals[i],vals[j]))
                     for a,(i,j) in zip(adds,ea.ALL_15_TREES[tree])]
        for a in nodes:
            earliest = max(pos[v] for v in a.srcs) + 1 + q
            if style & (1<<q):
                earliest = max(earliest, 100*a.dest)
            if a.dest==adds[-1] and hold:
                earliest = max(earliest, 100*a.dest)
            pos[a.dest] = earliest
        ops += nodes
    return sorted((pos[o.dest],o.dest,o) for o in ops)

def reference(seed):
    # Coordinates of a previous witness are usable without changing its inputs/routes.
    return [(100*o.dest,o.dest,o) for o in seed.pg.ops if o.code!='copy']

def allocate(seed, ar, selected, low, high, goal, mode):
    Q = len(ar)
    # Copies before each arithmetic event get separate positions per input root.
    # Incumbent copies keep a separate slot and their relative order.
    events = [(p,1,i,0) for i,(p,_,_) in enumerate(ar)]
    old = defaultdict(list)
    for o in seed.pg.ops:
        if o.code=='copy':
            r=seed.roots[o.dest]
            old[r].append(o)
            events.append((100*o.dest,0,o.dest,0))
    anchor = {}
    for idx,(p,_,_) in enumerate(ar):
        for r in selected:
            if mode.startswith('fullgap') or low <= p/100 <= high or (ar[idx][2].code=='mul' and
                    r in [seed.roots[s] for s in ar[idx][2].srcs]):
                anchor[r,idx] = (p,0,1000+(31-r if mode=='reverse' else r),idx)
                events.append(anchor[r,idx])
    if mode in ('capture','fork','fullgap','fullgap_coalesce'):
        for o in seed.pg.ops:
            if o.code!='copy' or (not mode.startswith('fullgap') and not low<=o.dest<=high):
                continue
            for r in selected:
                for side in (-1,1):
                    extra=(100*o.dest,0,o.dest*100+side*32+r,0)
                    if side<0:
                        extra=(extra[0],-1,extra[2],0)
                    anchor[r,side*(Q+o.dest)]=extra
                    events.append(extra)
    ticks = {event:i for i,event in enumerate(sorted(set(events)),1)}
    horizon = len(ticks)+1
    read = defaultdict(list)
    uses = defaultdict(list)
    birth = {}
    for i,(p,d,o) in enumerate(ar):
        tick = ticks[p,1,i,0]
        birth[d]=tick
        for s in o.srcs:
            if o.code=='mul':
                uses[seed.roots[s]].append((tick,s,i))
            else:
                read[s].append(tick)
    for v in seed.pg.outputs:
        read[v].append(horizon)
    plans=[]
    for r in range(32):
        u=uses[r]
        stamps=[t for t,_,_ in u]
        ids=[r]+[o.dest for o in old[r]]
        old_copies=tuple((ticks[100*o.dest,0,o.dest,0],ids.index(o.srcs[0]))
                         for o in old[r])
        routes=tuple(ids.index(src) for _,src,_ in u)
        shapes=set()
        def plan(cps, route):
            if any(cps[s-1][0]>=t for s,t in zip(route,stamps) if s):
                return
            rr=[[] for _ in range(len(cps)+1)]
            starts=[0]
            for i,(t,s) in enumerate(cps):
                if starts[s]>=t:
                    return
                starts.append(t)
                rr[s].append(t)
            for t,s in zip(stamps,route):
                rr[s].append(t)
            if all(rr):
                shapes.add((tuple((a,max(b),len(b)) for a,b in zip(starts,rr)),cps,route))
        plan(old_copies,routes)
        if not shapes or r in selected or mode=='fullgap_coalesce':
            plan((),(0,)*4)
        if r in selected:
            gaps=sorted({ticks[slot] for (root,_),slot in anchor.items() if root==r}
                        | {x for x,_ in old_copies})
            for a in gaps:
                eligible=[i for i,t in enumerate(stamps) if t>a]
                for bits in range(1,1<<len(eligible)):
                    rr=[0]*4
                    for j,i in enumerate(eligible):
                        rr[i]=(bits>>j)&1
                    plan(((a,0),),tuple(rr))
            if len(old_copies)>=2 or mode in ('relay','fork'):
                if not mode.startswith('fullgap'):
                    for a,b in it.combinations(gaps,2):
                        rr=tuple(int(t>a)+int(t>b) for t in stamps)
                        if 2 in rr:
                            plan(((a,0),(b,1)),rr)
                for j in range(len(old_copies)):
                    for a in gaps:
                        trial=list(old_copies)
                        trial[j]=(a,trial[j][1])
                        if all(x[0]<y[0] for x,y in zip(trial,trial[1:])):
                            plan(tuple(trial),routes)
            if mode=='fork':
                # Permit a retained original and two separately read captures.
                # The first may feed the second or both may read the original.
                # One capture sits at an old copy or at a use boundary.
                use_gaps={ticks[anchor[r,i]] for _,_,i in u if (r,i) in anchor}
                use_gaps.update(x for x,_ in old_copies)
                for a,b in it.combinations(gaps,2):
                    if a not in use_gaps and b not in use_gaps:
                        continue
                    choices=[range(1+int(a<t)+int(b<t)) for t in stamps]
                    for rr in it.product(*choices):
                        if 1 in rr and 2 in rr:
                            plan(((a,0),(b,0)),rr)
                        if 2 in rr and any(s==0 and t>a for s,t in zip(rr,stamps)):
                            plan(((a,0),(b,1)),rr)
        plans.append(sorted(shapes))
    for p,d,o in ar:
        assert read[d]
        plans.append([(((birth[d],max(read[d]),len(read[d])),),(),())])

    # Column occupancy is stored as two deltas per interval. A slack-flow
    # matrix equates per-tier occupancy plus idle capacity to the tier size.
    groups=len(plans)
    width=horizon+1
    space=K*width
    offsets=[0]
    cols=[]
    ranges=[]
    for g,variants in enumerate(plans):
        start=len(cols)
        for j,(iv,cps,rr) in enumerate(variants):
            for tiers in it.product(range(1,K+1),repeat=len(iv)):
                if g in selected and any(tiers[i+1]==tiers[s] for i,(_,s) in enumerate(cps)):
                    continue
                cols.append((g,j,tiers,sum(n*t for (_,_,n),t in zip(iv,tiers))))
                ranges.append(tuple(((t-1)*width+a+1,(t-1)*width+b+1)
                                    for (a,b,_),t in zip(iv,tiers)))
        offsets.append(len(cols))
        assert len(cols)>start
    ng=len(cols)
    gidx=np.fromiter((g for g,_,_,_ in cols),np.int32)
    costs=np.fromiter((c for _,_,_,c in cols),np.float64)
    ivs=np.zeros((ng,max(map(len,ranges)),2),np.int32)
    for n,ivs_n in enumerate(ranges):
        ivs[n,:len(ivs_n),:]=ivs_n
    beg,end=ivs[:,:,0],ivs[:,:,1]
    slack=np.arange(space)
    # Intervals cover gaps birth..last_read-1. Column deltas begin at
    # birth and end at last_read, where a destination can reuse the address.
    rhs=np.zeros(groups+space)
    rhs[:groups]=1
    rhs[groups+np.arange(K)*width]=CAP
    def matrix(ids):
        n=len(ids)
        rows=[gidx[ids],groups+slack,groups+slack[slack%width!=width-1]+1]
        columns=[np.arange(n),n+slack,n+slack[slack%width!=width-1]]
        data=[np.ones(n),np.ones(space),-np.ones(space-K)]
        for j in range(beg.shape[1]):
            ii=np.flatnonzero(beg[ids,j])
            rows.extend([groups-1+beg[ids[ii],j],groups-1+end[ids[ii],j]])
            columns.extend([ii,ii])
            data.extend([np.ones(len(ii)),-np.ones(len(ii))])
        A=coo_matrix((np.concatenate(data),(np.concatenate(rows),np.concatenate(columns))),
                     shape=(len(rhs),n+space)).tocsc()
        return A,np.r_[costs[ids],np.zeros(space)]
    active=np.ones(ng,bool) if ng<5200 else np.zeros(ng,bool)
    if not active.all():
        for i,(g,j,ts,_) in enumerate(cols):
            if len(plans[g])==1 or (len(ts)==1 or mode=='relay' and len(ts)==2):
                active[i]=True
    bound=-1
    for step in range(24):
        ids=np.flatnonzero(active)
        A,c=matrix(ids)
        lp=linprog(c,A_eq=A,b_eq=rhs,method='highs-ds',
                   options={'threads':1,'time_limit':3})
        if not lp.success:
            return 'lp_'+str(lp.status),bound,None
        dual=lp.eqlin.marginals
        scale=1024
        grid=np.rint(dual[groups:]*scale).astype(np.int64).reshape(K,width)
        grid=np.minimum.accumulate(np.minimum(grid[:,::-1],0),axis=1)[:,::-1]
        price=np.r_[0,grid.ravel()]
        net=costs.astype(np.int64)*scale-(price[beg]-price[end]).sum(axis=1)
        cert=int(np.minimum.reduceat(net,offsets[:-1]).sum()+CAP@grid[:,0])
        bound=cert/scale
        if bound>goal:
            return 'dual',bound,None
        ints=np.rint(lp.x[:len(ids)])
        if max(abs(ints-lp.x[:len(ids)]))<1e-7 and ints@c[:len(ids)]<=goal:
            chosen=ids[ints>0]
            status='optimal' if np.ceil(bound)==ints@c[:len(ids)] else 'feasible'
            break
        price=np.r_[0.,dual[groups:]]
        rc=costs-dual[gidx]-(price[beg]-price[end]).sum(axis=1)
        if step==23 or min(rc)>-1e-6:
            # Reduced-cost fixing against the certified rational dual permits
            # an exact integer cutoff test using only reachable columns.
            minimum=np.minimum.reduceat(net,offsets[:-1])
            ids=np.flatnonzero(net-minimum[gidx] <= goal*scale-cert)
            if len(ids)==0:
                return 'dual',bound,None
            A,c=matrix(ids)
            A=vstack([A,c[None,:]],format='csc')
            z=milp(c,integrality=np.r_[np.ones(len(ids)),np.zeros(space)],
                   bounds=Bounds(0,np.r_[np.ones(len(ids)),np.full(space,np.inf)]),
                   constraints=LinearConstraint(A,np.r_[rhs,-np.inf],np.r_[rhs,goal]),
                   options={'threads':1,'mip_rel_gap':0,'time_limit':2})
            if z.x is None:
                return 'mip_'+str(z.status),bound,None
            chosen=ids[z.x[:len(ids)]>.5]
            status='optimal' if z.status==0 else 'feasible'
            break
        for start,stop in zip(offsets,offsets[1:]):
            ii=np.flatnonzero((~active[start:stop]) & (rc[start:stop]<-1e-6))+start
            if len(ii):
                active[ii[np.argsort(rc[ii])[:12]]]=True
    assert len(chosen)==groups
    ops=[]
    selected_tiers={}
    route={}
    synthetic=500
    for idx in chosen:
        g,j,ts,_=cols[idx]
        iv,cps,rs=plans[g][j]
        if g>=32:
            p,d,o=ar[g-32]
            tick=birth[d]
            srcs=tuple(route[tick,seed.roots[s]] for s in o.srcs) if o.code=='mul' else o.srcs
            ops.append((tick,ea.SSAOp(o.code,d,srcs)))
            selected_tiers[d]=ts[0]
            continue
        ids_g=[g]
        selected_tiers[g]=ts[0]
        for (tick,src),tier in zip(cps,ts[1:]):
            synthetic+=1
            ops.append((tick,ea.SSAOp('copy',synthetic,(ids_g[src],))))
            selected_tiers[synthetic]=tier
            ids_g.append(synthetic)
        for (t,_,_),r in zip(uses[g],rs):
            route[t,g]=ids_g[r]
    ordered=[o for _,o in sorted(ops,key=lambda x:x[0])]
    pg=ea.canonicalize_ssa(ea.SSAProgram(ordered,seed.pg.outputs))
    assert len(pg.ops)==len(ordered)
    n,b,e,r,_,_=ea.extract_liveness_and_cliques(pg)
    tiers=[selected_tiers[v] for v in list(range(32))+[o.dest for o in ordered]]
    ir=ea.emit_ir_from_ssa(pg,ea.color_tiers_fast(n,b,e,r,tiers))
    score=ea.verify_and_score_ir(ir)
    assert score==int(costs[chosen].sum())<=goal
    return status,bound,ir

def evaluate(job):
    key, pair, slots, trees, style, hold, mode, goal = job
    if isinstance(pair,str):
        seed=Seed(Path(pair).read_text())
        ar=reference(seed)
        chosen=set(slots)
        low,high=trees
    else:
        seed=INC
        ar=timeline(pair,slots,trees,style,hold)
        chosen={v for m in pair for v in sources[m]}
        low=min(min(pair),*(x for x,_ in slots))-3
        high=max(max(pair),*(x for x,_ in slots))+4
        if mode=='expanded':
            chosen.update(v for p,d,o in ar if low<=p/100<=high and o.code=='mul'
                          for v in sources[d] if v<16)
    status,bound,ir=allocate(seed,ar,chosen,low,high,goal,mode)
    rec=dict(key=key,pair=pair,slots=slots,trees=trees,style=style,hold=hold,mode=mode,
             status=status,bound=bound)
    if ir:
        path=W/f'panel_{key}.ir'
        path.write_text(ir)
        rec.update(score=ea.verify_and_score_ir(ir),file=str(path))
    return rec

def jobs(section):
    tied=P/'shared_swap/incumbent_49_2_54_1_50_eager_5_3.ir'
    if section=='control':
        for j,(seed,roots,limits) in enumerate([
            (W/'incumbent.ir',[],[0,0]), (tied,[3,29,30],[42,59]),
            (P/'best_moved_incumbent.ir',[2,3,24,28],[33,43]),
            (W/'incumbent.ir',[3,29,30],[42,59])]):
            yield f'control{j}',str(seed),roots,limits,0,False,'single',667
        return
    if section=='opening':
        pairs=[(49,54),(48,51),(37,44),(39,48),(41,48),(44,49),(52,55),
               (51,54),(37,39),(39,41),(46,61),(48,54)]
    elif section=='late':
        pairs=[(139,141),(149,150),(149,145),(159,158),(139,138),(145,147),
               (149,158),(150,147)]
    elif section=='relay':
        pairs=[(49,54),(48,51),(37,44),(39,48),(41,48),(52,55),(139,141),(149,150)]
    else:
        raise ValueError(section)
    pairs=[(a,b) for a,b in pairs if owners[a]!=owners[b]]
    rng=random.Random(36+len(section))
    for j in range(1800):
        p,q=pairs[j%len(pairs)]
        family=j//len(pairs)
        if family<20:
            center=(p+q)//2
            cuts=[
                ((q,-12),(p,12)),((p,0),(p,14)),((q,-14),(q,0)),
                ((center,-14),(center,14)),((center,14),(center,-14)),
                ((p,-12),(q,12)),((p,12),(q,-12)),
                ((p-2,12),(q-2,12)),((p+2,12),(q+2,12)),
                ((q-2,12),(p+2,12))]
            slots=cuts[family%len(cuts)]
            trees=(-1,-1)
            style=0 if family<len(cuts) else 3
        else:
            if rng.random()<.5:
                center=rng.randint(p-2,q+2)
                slots=((center,rng.choice([-15,15])),(center,rng.choice([-12,12])))
            else:
                dp=rng.choice([-5,-3,-2,-1,0,1,2,3,5])
                dq=rng.choice([-5,-3,-2,-1,0,1,2,3,5])
                slots=((p+dp,11),(q+dq,18))
            trees=tuple(rng.choice([-1,-1,-1]+list(range(15))) for _ in range(2))
            style=rng.randrange(4)
        mode='relay' if section=='relay' else ('expanded' if family%7==6 else 'single')
        yield f'{section}{j}',(p,q),slots,trees,style,family%4!=3,mode,666

if __name__=='__main__':
    import warnings
    warnings.filterwarnings('ignore',message='Unrecognized options')
    section=sys.argv[1]
    count=int(sys.argv[2])
    with Pool(int(sys.argv[3])) as pool:
        for rec in pool.imap_unordered(evaluate,it.islice(jobs(section),count)):
            print(json.dumps(rec),flush=True)
            if rec.get('score',667)<667:
                break
