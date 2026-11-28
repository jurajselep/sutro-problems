"""HiGHS replay for the price-guided ready-frontier cutoff experiment."""
import argparse
from collections import Counter
from pathlib import Path
from time import monotonic

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix

from cutset_profiles import graph, ready_path
from frontier_profiles import WORK, ea, mask
from joint_profiles import cuts, maximal, ssa_ids
from storage_dual import priced_bound


class Model:
    def __init__(self, reads, tiers, cap, cliques, slack, excess, priced):
        self.tiers = tiers
        self.cost = [read*t for read in reads for t in range(1,tiers+1)]
        self.bounds = [int(e <= slack) for row in excess for e in row]
        self.rows, self.cols, self.entries = [], [], []
        self.lower, self.upper = [], []
        self.triggers = {}
        for v in range(len(reads)):
            self.row([(v*tiers+t,1) for t in range(tiers)],1,1)
        self.row(enumerate(self.cost), hi=cap)
        for clique in cliques:
            self.capacity(clique)
        for ids,t,capacity,price in priced:
            if price > slack:
                self.row([(v*tiers+t,1) for v in ids], lo=capacity)

    def row(self, terms, lo=-np.inf, hi=np.inf):
        for col, coeff in terms:
            if coeff:
                self.rows.append(len(self.lower))
                self.cols.append(col)
                self.entries.append(coeff)
        self.lower.append(lo)
        self.upper.append(hi)

    def capacity(self, clique, trigger=None):
        values = list(ssa_ids(clique))
        for t in range(self.tiers):
            cap = 2*t+1
            if len(values) <= cap:
                continue
            terms = [(v*self.tiers+t,1) for v in values]
            if trigger is not None:
                terms.append((trigger,len(values)-cap))
                cap = len(values)
            self.row(terms, hi=cap)

    def require_one(self, cliques):
        for clique in cliques:
            if clique not in self.triggers:
                trigger = len(self.cost)
                self.cost.append(0)
                self.bounds.append(1)
                self.triggers[clique] = trigger
                self.capacity(clique,trigger)
        self.row([(self.triggers[c],1) for c in cliques],lo=1)

    def solve(self, seconds):
        shape = len(self.lower),len(self.cost)
        A = coo_matrix((self.entries,(self.rows,self.cols)),shape=shape).tocsc()
        return milp(c=self.cost,integrality=np.ones(shape[1]),bounds=Bounds(0,self.bounds),
                    constraints=LinearConstraint(A,self.lower,self.upper),
                    options={"time_limit":seconds,"mip_rel_gap":0})


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--anchor",type=Path,default=WORK/"control.ir")
    ap.add_argument("--windows",required=True)
    ap.add_argument("--limit",type=float,default=25)
    ap.add_argument("--band",type=int,default=5)
    ap.add_argument("--tier",type=int,default=8)
    ap.add_argument("--cap",type=int,default=664)
    ap.add_argument("--label",default="highs_cutset")
    args = ap.parse_args()
    start = monotonic()
    pg, _ = ea.parse_ir_to_ssa(args.anchor.read_text())
    life = ea.extract_liveness_and_cliques(pg)
    n, _, _, reads, _, _ = life
    identity = tuple(range(len(pg.ops)))
    regions = sorted(tuple(map(int,w.split(":"))) for w in args.windows.split(","))
    assert all(a[1] <= b[0] for a,b in zip(regions,regions[1:]))
    graphs = [graph(pg,life,a,b,args.band) for a,b in regions]
    fixed = maximal([c for gap,c in enumerate(cuts(pg,identity)) if
                     not any(a < gap < b for a,b in regions)]
                    + [cl for g in graphs for cl in g[2]])
    all_cliques = set.union(*(set(g[1].values()) for g in graphs))
    estimate, excess, priced = priced_bound(reads,fixed,args.tier)
    slack = 1024*args.cap-estimate
    print("graph", [len(g[1]) for g in graphs], "fixed",len(fixed),
          "dual",estimate/1024,flush=True)
    if slack < 0:
        print("DUAL_INFEASIBLE",flush=True)
        return
    model = Model(reads,args.tier,args.cap,fixed,slack,excess,priced)
    rounds = Counter()
    while (remaining := args.limit - (monotonic()-start)) > 0:
        answer = model.solve(remaining)
        rounds["solver"] += 1
        if answer.x is None:
            print("status",answer.status,answer.message,"rounds",dict(rounds),flush=True)
            return
        table = answer.x[:n*args.tier].reshape(n,args.tier)
        assert (abs(table-table.round()) < 1e-4).all()
        tiers = (table.argmax(axis=1)+1).tolist()
        tier_masks = [mask(v for v in range(n) if tiers[v] == t)
                      for t in range(1,args.tier+1)]
        allowed = {clique for clique in all_cliques if
                   all((clique & tm).bit_count() <= 2*t-1 for t,tm in enumerate(tier_masks,1))}
        order = list(identity)
        failed = []
        for (a,b),g in zip(regions,graphs):
            path, blocked = ready_path(g,allowed)
            if path is None:
                assert blocked
                failed.append(blocked)
                model.require_one(blocked)
                rounds[f"clause{len(blocked)}"] += 1
            else:
                order[a:b] = [a+j for j in path]
        if not failed:
            q = ea.canonicalize_ssa(ea.SSAProgram([pg.ops[i] for i in order],pg.outputs))
            assigned = tiers[:32]+[tiers[pg.ops[i].dest] for i in order]
            n,b,e,r,*_ = ea.extract_liveness_and_cliques(q)
            ir = ea.emit_ir_from_ssa(q,ea.color_tiers_fast(n,b,e,r,assigned))
            score = ea.verify_and_score_ir(ir)
            assert score <= args.cap
            (WORK/f"{args.label}_best.ir").write_text(ir)
            (WORK/f"{args.label}_order.txt").write_text(repr(order)+"\n")
            print("score",score,"rounds",dict(rounds),flush=True)
            return
    print("TIME_LIMIT","rounds",dict(rounds),flush=True)


if __name__ == "__main__":
    main()
