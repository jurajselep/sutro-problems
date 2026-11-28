"""Independent MILP: use one binary past-appearance flag per demand cut."""
from collections import defaultdict
from math import isqrt
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix
from alloc_modes import alloc

def run(seconds, reroute, no_slow):
    data, ops, _, demand = alloc.parse()
    variables = []
    rows, cols, values, lower, upper = [], [], [], [], []
    assignments = defaultdict(list)
    live = defaultdict(list)
    cheap = defaultdict(list)
    aliases = defaultdict(list)
    reqs = defaultdict(list)
    if reroute:
        for cut, (_, _, sources) in enumerate(ops):
            for port, i in enumerate(sources):
                if data[i].direction in demand:
                    reqs[data[i].direction].append((cut,port))
    def constraint(indices, factors, lo, hi):
        rows.extend([len(lower)] * len(indices))
        cols.extend(indices)
        values.extend(factors)
        lower.append(lo)
        upper.append(hi)
    for i, value in enumerate(data):
        u = value.direction
        for tier in range(1, 2+isqrt(len(data)+8)):
            flexible = u in reqs
            ends = {value.birth+1} if flexible else {value.end}
            if flexible:
                ends.update(d+1 for d,_ in reqs[u] if d >= value.birth)
            elif u is not None and tier <= 2:
                ends.update(max(value.end,d+1) for d in demand[u] if d >= value.birth)
            for end in sorted(ends):
                index = len(variables)
                variables.append(0 if flexible else tier*len(value.reads))
                if flexible:
                    aliases[u].append((i,tier,value.birth,end,index))
                assignments[i].append(index)
                for cut in range(value.birth,end):
                    live[tier,cut].append(index)
                if u is not None and tier <= 2:
                    cheap[u].append((value.birth,end,index))
    for indices in assignments.values():
        constraint(indices, [1]*len(indices), 1, 1)
    for (tier,_), indices in live.items():
        constraint(indices, [1]*len(indices), 0, 2*tier-1)
    for u, req in reqs.items():
        for cut, port in req:
            choices = defaultdict(list)
            for i, tier, b, e, index in aliases[u]:
                if b <= cut < e:
                    choices[i,tier].append(index)
            reads = []
            for (_,tier), indices in choices.items():
                r = len(variables)
                variables.append(tier)
                reads.append(r)
                constraint(indices+[r], [1]*len(indices)+[-1], 0, np.inf)
            constraint(reads,[1]*len(reads),1,1)
    for u, cuts in demand.items() if no_slow else ():
        for cut in cuts:
            past = [i for b,_,i in cheap[u] if b <= cut]
            present = [i for b,e,i in cheap[u] if b <= cut < e]
            y = len(variables)
            variables.append(0)
            constraint(past+[y], [1]*len(past)+[-len(past)], -np.inf, 0)
            constraint(present+[y], [1]*len(present)+[-1], 0, np.inf)
    matrix = coo_matrix((values,(rows,cols)),shape=(len(lower),len(variables))).tocsc()
    result = milp(variables, integrality=np.ones(len(variables)), bounds=Bounds(0,1),
                  constraints=LinearConstraint(matrix,lower,upper),
                  options={'time_limit':seconds, 'mip_rel_gap':0})
    print(result.status,result.fun,result.mip_dual_bound,result.message,flush=True)

if __name__ == '__main__':
    import sys
    run(float(sys.argv[1]), '--reroute' in sys.argv, '--baseline' not in sys.argv)
