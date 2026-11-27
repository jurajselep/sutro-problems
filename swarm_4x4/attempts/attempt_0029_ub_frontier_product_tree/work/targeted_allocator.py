"""Joint tier and input-replica allocation on fixed arithmetic event orders."""
import argparse
import itertools
import json
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, linprog, milp
from scipy.sparse import coo_matrix

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
sys.path.insert(0, str(next((ROOT / 'swarm_4x4/attempts').glob('attempt_0009*/work'))))
import exact_alloc as ea

K = 7
EXTRA_CAPTURE = {}


def build(seed, two):
    prog, phys = ea.parse_ir_to_ssa(seed)
    # A copy belongs to its ultimate semantic input. Arithmetic results stay in SSA.
    root = {v: v for v in range(32)}
    birth = {v: 0 for v in range(32)}
    copies, uses, optional = defaultdict(list), defaultdict(list), defaultdict(set)
    old_uses, arithmetic, source_at = defaultdict(list), [], {}
    tick = 0
    for v in range(32):
        tick += 1
        optional[v].add(tick)
    ar_idx = 0
    for op in prog.ops:
        if op.code != 'copy':
            for v in EXTRA_CAPTURE.get(ar_idx, ()):
                tick += 1
                optional[v].add(tick)
            ar_idx += 1
        if op.code == 'copy':
            src = op.srcs[0]
            v = root[src]
            assert v < 32
            tick += 1
            copies[v].append((tick, op.dest, src))
            optional[v].add(tick)
            root[op.dest] = v
        else:
            for s in op.srcs:
                if root[s] < 32:
                    tick += 1
                    optional[root[s]].add(tick)
            tick += 1
            arithmetic.append((tick, op))
            root[op.dest] = op.dest
            for s in op.srcs:
                if root[s] < 32:
                    source_at[tick, root[s]] = s
                    uses[root[s]].append(tick)
        birth[op.dest] = tick
        for s in op.srcs:
            old_uses[s].append(tick)
    exit_tick = tick + 1
    for v in prog.outputs:
        old_uses[v].append(exit_tick)
    plans = []
    tiers, shapes, fixed = [], [], []
    # A shape has window lifetimes, copy source IDs, and the four read routes.
    for v in range(32):
        u = tuple(uses[v])
        assert len(u) == 4
        variants = set()
        def append_variant(cps, routes):
            starts = (0,) + tuple(step for step, _ in cps)
            readers = [[] for _ in starts]
            for step, src in cps:
                readers[src].append(step)
            for step, src in zip(u, routes):
                readers[src].append(step)
            if any(not r for r in readers):
                return
            iv = tuple((s, max(r), len(r)) for s, r in zip(starts, readers))
            variants.add((iv, tuple(cps), tuple(routes)))
        append_variant([], (0, 0, 0, 0))
        for when in sorted(optional[v]):
            for mask in range(1, 16):
                r = tuple((mask >> i) & 1 for i in range(4))
                if all(not j or when < t for j, t in zip(r, u)):
                    append_variant([(when, 0)], r)
        if two:
            # Every two-hop serial migration using two use-adjacent copy slots.
            for a, b in itertools.combinations(sorted(optional[v]), 2):
                for mode in ('successive', 'cache_twice'):
                    if mode == 'successive':
                        route = tuple(int(t>a) + int(t>b) for t in u)
                        if len(set(route)) < 2 or 2 not in route:
                            continue
                        append_variant([(a,0), (b,1)], route)
                    else:
                        before = [i for i,t in enumerate(u) if a<t<b]
                        after = [i for i,t in enumerate(u) if b<t]
                        if before and after:
                            route = [0]*4
                            route[before[0]] = 1
                            route[after[0]] = 2
                            append_variant([(a,0),(b,0)], route)
        old = [v] + [dst for _,dst,_ in copies[v]]
        idx = {d:j for j,d in enumerate(old)}
        cp = tuple((t,idx[src]) for t,_,src in copies[v])
        old_route = tuple(idx[source_at[t,v]] for t in u)
        append_variant(cp, old_route)
        old_tiers = tuple(ea.addr_cost(phys[d]) for d in old)
        ss = sorted(variants)
        shapes.append(ss)
        cols = []
        hints = []
        for p,(iv, c, r) in enumerate(ss):
            for ts in itertools.product(range(1, K+1), repeat=len(iv)):
                if (c != cp or r != old_route or ts != old_tiers) and any(ts[j+1] == ts[src] for j,(_,src) in enumerate(c)):
                    continue
                if c == cp and r == old_route and ts == old_tiers:
                    hints.append(len(cols))
                cols.append((p, ts))
        tiers.append(cols)
        assert len(hints) == 1
        fixed.append(hints[0])
    ar = []
    for t,o in arithmetic:
        g = len(shapes)
        iv = ((t, max(old_uses[o.dest]), len(old_uses[o.dest])),)
        shapes.append([(iv, (), ())])
        tiers.append([(0,(j,)) for j in range(1,K+1)])
        fixed.append(ea.addr_cost(phys[o.dest])-1)
        ar.append((g,o,t))
    return shapes, tiers, fixed, exit_tick, ar, prog.outputs, root, uses


def solve(seed, path, two, limit, logfile, target=None):
    started = time.monotonic()
    info = build(seed,two)
    shapes, tiers, fixed, horizon, arithmetic, outs, root, uses = info
    groups = len(shapes)
    sizes = np.array([len(c) for c in tiers])
    offsets = np.r_[0,np.cumsum(sizes)]
    num = offsets[-1]
    max_lives = max(len(ts) for variants in tiers for _,ts in variants)
    first = np.zeros((num,max_lives),np.int32)
    end = np.zeros_like(first)
    cost = np.empty(num)
    allgroups = np.repeat(np.arange(groups,dtype=np.int32),sizes)
    for g,candidates in enumerate(tiers):
        for j,(p,ts) in enumerate(candidates,offsets[g]):
            iv = shapes[g][p][0]
            cost[j] = sum(n*t for (_,_,n),t in zip(iv,ts))
            for h,((a,b,_),t) in enumerate(zip(iv,ts)):
                first[j,h] = 1 + (t-1)*(horizon+1) + a
                end[j,h] = 1 + (t-1)*(horizon+1) + b
    nb = K*(horizon+1)
    # Difference of occupancy between consecutive gaps, plus idle slots for each tier.
    row_slack = []; col_slack = []; data_slack = []
    rhs = np.zeros(groups+nb)
    rhs[:groups] = 1
    for tier in range(K):
        base = tier*(horizon+1)
        rhs[groups+base] = 2*tier+1
        for j in range(horizon+1):
            r = base+j
            col_slack.append(r); row_slack.append(groups+r); data_slack.append(1)
            if j < horizon:
                col_slack.append(r); row_slack.append(groups+r+1); data_slack.append(-1)
    def matrix(ids):
        n = len(ids)
        r=[allgroups[ids],np.array(row_slack)]
        c=[np.arange(n),np.array(col_slack)+n]
        d=[np.ones(n),np.array(data_slack)]
        for i in range(max_lives):
            ni=np.flatnonzero(first[ids,i])
            c.extend((ni,ni))
            r.extend((groups-1+first[ids[ni],i],groups-1+end[ids[ni],i]))
            d.extend((np.ones(len(ni)),-np.ones(len(ni))))
        return coo_matrix((np.concatenate(d),(np.concatenate(r),np.concatenate(c))),
            shape=(len(rhs),n+nb)).tocsc(), np.r_[cost[ids],np.zeros(nb)]
    baseline = offsets[:-1]+fixed
    seedscore = ea.verify_and_score_ir(seed)
    assert cost[baseline].sum() == seedscore
    target = seedscore-1 if target is None else target
    active = np.zeros(num,bool)
    active[baseline]=True
    for g in range(groups):
        # Activate original routing with unrestricted coloring; include all no-copy choices.
        old_shape = tiers[g][fixed[g]][0]
        for k,(p,_) in enumerate(tiers[g]):
            if p == old_shape or len(shapes[g][p][0])==1:
                active[offsets[g]+k]=True
    def log(**kwargs):
        rec=dict(elapsed=round(time.monotonic()-started,2),**kwargs)
        print(json.dumps(rec),file=logfile,flush=True)
    log(seed_score=seedscore, tiers=K, total_plans=int(num), two_hop=two)
    result=None
    for iteration in range(65):
        ids = np.flatnonzero(active)
        a,c=matrix(ids)
        lp=linprog(c, A_eq=a,b_eq=rhs,bounds=(0,None),method="highs-ds",
                   options={"threads":1,"time_limit":12})
        if not lp.success:
            log(lp_status=lp.message)
            return
        eq=lp.eqlin.marginals
        prices=np.r_[0.,eq[groups:]]
        reduced=cost-eq[allgroups]-(prices[first]-prices[end]).sum(axis=1)
        mins=np.minimum.reduceat(reduced,offsets[:-1])
        # Round the dual to a rational grid, enforce every slack inequality,
        # then reprice every enumerated column using exact integer arithmetic.
        scale = 1024
        dual = np.rint(eq[groups:]*scale).astype(np.int64).reshape(K,horizon+1)
        dual = np.minimum.accumulate(np.minimum(dual[:,::-1],0),axis=1)[:,::-1]
        assert (dual[:,:-1] <= dual[:,1:]).all() and (dual[:,-1]<=0).all()
        grid = np.r_[0,dual.ravel()]
        net = cost.astype(np.int64)*scale-(grid[first]-grid[end]).sum(axis=1)
        alpha = np.minimum.reduceat(net,offsets[:-1])
        objective = int(alpha.sum() + np.dot(np.arange(1,2*K,2),dual[:,0]))
        lb = objective/scale
        log(iteration=iteration,active=len(ids),restricted_lp=round(lp.fun,6),
            full_relaxation_lower_bound=lb,dual_numerator=objective,dual_denominator=scale)
        if lb > target + 0.00001:
            log(result="integer improvement excluded by pricing bound",seed_score=seedscore)
            return
        if lb > lp.fun-.00001 or time.monotonic()-started > limit*.55:
            break
        for g in range(groups):
            sl=slice(offsets[g],offsets[g+1])
            rs=reduced[sl]
            if rs.min() < -.000001:
                candidates=np.where((rs < -.000001)&~active[sl])[0]
                if len(candidates):
                    top=candidates[np.argsort(rs[candidates],kind='stable')[:6]]
                    active[offsets[g]+top]=True
    # All active columns, plus inexpensive omitted columns around the current dual.
    if result is None:
        for g in range(32):
            sl=slice(offsets[g],offsets[g+1])
            rs=reduced[sl]
            ids=np.where(~active[sl])[0]
            top=ids[np.argsort(rs[ids],kind='stable')[:24]]
            active[offsets[g]+top]=True
        ids=np.flatnonzero(active); a,c=matrix(ids); n=len(ids)
        integer=np.r_[np.ones(n),np.zeros(nb)]
        options={"threads":1,"time_limit":max(2,limit-(time.monotonic()-started)),"mip_rel_gap":0.0}
        # Objective cutoff makes an incumbent equivalent to an actual improvement.
        from scipy.sparse import vstack,csr_matrix
        a=vstack((a,csr_matrix(c.reshape(1,-1))),format='csc')
        constraints=LinearConstraint(a,np.r_[rhs,-np.inf],np.r_[rhs,target])
        m=milp(c,integrality=integer,bounds=Bounds(0,np.inf),constraints=constraints,options=options)
        log(mip_status=m.message,branches=getattr(m,"mip_node_count",None),
            mip_objective=m.fun,active=len(ids))
        if m.x is None: return
        chosen=ids[np.flatnonzero(m.x[:n]>.5)]
        assert len(chosen)==groups
        choice=[tiers[g][col-offsets[g]] for g,col in enumerate(chosen)]
        events=[]; source_read={}; fresh=10000
        for v in range(32):
            p,ts=choice[v]; iv,cps,r=shapes[v][p]
            vs=[v]
            for t,prior in cps:
                dest=fresh; fresh+=1
                events.append((t,ea.SSAOp("copy",dest,(vs[prior],)),ts[len(vs)]))
                vs.append(dest)
            for t,j in zip(uses[v],r):
                source_read[t,v]=vs[j]
        for g,op,t in arithmetic:
            p,ts=choice[g]
            src=tuple(source_read[t,root[s]] if root[s]<32 else s for s in op.srcs)
            events.append((t,ea.SSAOp(op.code,op.dest,src),ts[0]))
        events.sort(key=lambda e:e[0])
        pg=ea.canonicalize_ssa(ea.SSAProgram([x[1] for x in events],outs))
        assert len(pg.ops)==len(events)
        nv,b,e,r,_,_=ea.extract_liveness_and_cliques(pg)
        selected_tiers=[choice[v][1][0] for v in range(32)]+[k for _,_,k in events]
        ir=ea.emit_ir_from_ssa(pg,ea.color_tiers_fast(nv,b,e,r,selected_tiers))
        score=ea.verify_and_score_ir(ir)
        assert score==round(m.fun)
        path.write_text(ir)
        log(verified_score=score, output=path.name)


if __name__ == '__main__':
    p=argparse.ArgumentParser()
    p.add_argument('seed',type=Path);p.add_argument('output',type=Path)
    p.add_argument('--two',action='store_true');p.add_argument('--limit',type=float,default=50)
    p.add_argument('--log',type=Path,required=True)
    args=p.parse_args()
    with args.log.open('w') as log:
        solve(args.seed.read_text(),args.output,args.two,args.limit,log)
