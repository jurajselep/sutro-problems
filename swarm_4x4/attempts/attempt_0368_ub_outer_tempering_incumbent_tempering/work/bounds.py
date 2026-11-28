"""Read bounds for one arithmetic DAG, including an input-copy relaxation."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys
import numpy as np
from scipy.optimize import linear_sum_assignment, linprog
from scipy.sparse import coo_matrix

from laderman import (SSAOp, SSAProgram, addr_cost, parse_ir_to_ssa,
                      extract_liveness_and_cliques)

HERE = Path(__file__).resolve().parent
SCALE = 1_000_000


def input_charge(prog, arbitrary_routes):
    # If two binary operands are distinct values, their read cost is at least
    # 3 plus the excess over tier 2 of each operand. Charge all output reads
    # independently at the first 16 physical addresses.
    uses = Counter()
    root = list(range(32))
    binary = copies = 0
    for op in prog.ops:
        assert op.dest == len(root)
        if op.code == "copy":
            copies += 1
            root.append(root[op.srcs[0]])
            if not arbitrary_routes:
                uses[op.srcs[0]] += 1
        else:
            binary += 1
            assert len({root[v] for v in op.srcs}) == 2
            root.append(op.dest)
            uses.update(root[u] if arbitrary_routes else u for u in op.srcs)
    matrix = []
    for u in range(32):
        assert uses[u]>0
        row = []
        for address in range(1,33):
            tier = addr_cost(address)
            excess = uses[u]*max(tier-2,0)
            # If any copy tree starts at u, its first copy alone costs tier.
            # Otherwise all u's arithmetic reads pay the home excess.
            row.append(min(excess,tier) if arbitrary_routes else excess)
        matrix.append(row)
    rows, columns = linear_sum_assignment(matrix)
    excess = sum(matrix[i][j] for i,j in zip(rows,columns))
    # Fixed copies pay 1 each, plus excess on any input copy source (included
    # in the matrix), a lower bound even if the source occupies tier >= 3.
    copy_reads = 0 if arbitrary_routes else copies
    return 3*binary+copy_reads+sum(addr_cost(i) for i in range(1,17))+excess


def forced_cliques(prog, actual, eligible=None):
    # before[v] holds births that must occur strictly before v's last read.
    n = 32 + len(prog.ops)
    past = [0]*n
    before = [0]*n
    home = (1<<32)-1
    for op in prog.ops:
        strict = home
        for v in op.srcs:
            strict |= past[v] | (1<<v)
        past[op.dest] = strict
        for v in op.srcs:
            before[v] |= strict
    for v in prog.outputs:
        before[v] = (1<<n)-1
    neighbors = [set() for _ in range(n)]
    for u,v in combinations(range(n),2):
        if (before[u] >> v)&1 and (before[v] >> u)&1:
            neighbors[u].add(v)
            neighbors[v].add(u)
    assert all(set(c)-{v} <= neighbors[v] for c in [range(32),prog.outputs] for v in c)
    if eligible is not None:
        neighbors = [adjacent & eligible if u in eligible else set()
                     for u,adjacent in enumerate(neighbors)]
    cliques = set()
    for u in range(n):
        for v in sorted(neighbors[u]):
            if u>=v:
                continue
            clique = {u,v}
            remaining = neighbors[u] & neighbors[v]
            while remaining:
                w = max(remaining,key=lambda w:(len(neighbors[w] & remaining),-w))
                clique.add(w)
                remaining &= neighbors[w]
            cliques.add(tuple(sorted(clique)))
    for clique in cliques:
        assert all(set(clique)-{v} <= neighbors[v] for v in clique)
        assert any(set(clique) <= set(c) for c in actual)
    return sorted(cliques)


def intermediate_charge(prog):
    # Drop routing copies and join only strict dependencies of arithmetic reads.
    aliases = list(range(32))
    ops = []
    for op in prog.ops:
        inputs = tuple(aliases[v] for v in op.srcs)
        if op.code == "copy":
            aliases.append(inputs[0])
        else:
            fresh = 32 + len(ops)
            aliases.append(fresh)
            ops.append(SSAOp(op.code,fresh,inputs))
    bare = SSAProgram(ops,tuple(aliases[v] for v in prog.outputs))
    n,_,_,_,actual,_ = extract_liveness_and_cliques(bare)
    intermediate = set(range(32,n)) - set(bare.outputs)
    groups = forced_cliques(bare,actual,intermediate)

    # For a clique crossing any cut, at most t^2 values have a representative
    # in the cheapest t^2 addresses. Each remaining value needs a later read
    # at an expensive address, either to satisfy its consumer or to copy it.
    # Disjoint semantic groups at each threshold charge disjoint reads.
    charges = {}
    for tier in range(2,9):
        available = set(intermediate)
        selected = []
        while True:
            subset = max((available.intersection(group) for group in groups),
                         default=set(),key=len)
            if len(subset)<=tier*tier:
                break
            selected.append(len(subset))
            available -= subset
        if selected:
            charges[tier] = selected
    count = sum(size-tier*tier for tier,groups in charges.items() for size in groups)
    return count, charges


def price_bound(weights, cliques):
    n = len(weights)
    tiers = 8
    weights = np.asarray(weights,dtype=np.int64)
    costs = weights[:,None]*np.arange(1,tiers+1)
    x_count = n*tiers
    a_eq = coo_matrix((np.ones(x_count),
                       (np.repeat(np.arange(n),tiers),np.arange(x_count))),
                      shape=(n,x_count)).tocsr()
    priced = [(group,t) for group in cliques for t in range(tiers)
              if len(group)>2*t+1]
    columns = [v*tiers+t for group,t in priced for v in group]
    rows = np.repeat(np.arange(len(priced)),[len(group) for group,_ in priced])
    a_ub = coo_matrix((np.ones(len(columns),dtype=np.int64),(rows,columns)),
                      shape=(len(priced),x_count)).tocsr()
    limits = np.array([2*t+1 for _,t in priced],dtype=np.int64)
    result = linprog(costs.ravel(),A_eq=a_eq,b_eq=np.ones(n),A_ub=a_ub,b_ub=limits,
                     method="highs")
    assert result.success,result.message
    prices = np.maximum(0,np.rint(-result.ineqlin.marginals*SCALE)).astype(np.int64)
    prices_per_value = (a_ub.T@prices).reshape(n,tiers)
    # Higher tiers have zero prices and increasing charged read fees.
    best_reduced = np.minimum((costs*SCALE+prices_per_value).min(axis=1),
                              weights*(tiers+1)*SCALE)
    numerator = int(best_reduced.sum()-limits@prices)
    return (numerator+SCALE-1)//SCALE


def main(paths):
    for path in paths:
        p,_ = parse_ir_to_ssa(Path(path).read_text())
        n,_,_,weights,actual,_ = extract_liveness_and_cliques(p)
        forced = forced_cliques(p,actual)
        extra, packed = intermediate_charge(p)
        print(path, "binary ops", sum(op.code!="copy" for op in p.ops),
              "reroutable input charge", input_charge(p,True),
              "disjoint intermediate charges",packed,
              "reroutable combined bound",input_charge(p,True)+extra,
              "fixed input charge",input_charge(p,False),
              "forced cliques",len(forced),"fixed DAG bound",price_bound(weights,forced),
              "fixed trace bound",price_bound(weights,actual),flush=True)


if __name__=="__main__":
    main(sys.argv[1:])
