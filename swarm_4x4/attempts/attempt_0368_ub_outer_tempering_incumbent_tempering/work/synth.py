"""Minimum add/subtract DAG in the cancellation-free signed subset model."""
from itertools import combinations
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix


def canonical(terms):
    terms = tuple(sorted(terms, key=abs))
    sign = 1 if terms[0] > 0 else -1
    return tuple(sign * term for term in terms), sign


def synthesize(targets):
    targets = {canonical(terms)[0] for terms in targets}
    universe = sorted({canonical(part)[0] for terms in targets
                       for size in range(2,len(terms)+1)
                       for part in combinations(terms,size)}, key=lambda x:(len(x),x))
    indices = {key:i for i,key in enumerate(universe)}
    rows = []
    low = []
    high = []
    recipes = []

    def constrain(entries,l,h):
        rows.append(entries)
        low.append(l)
        high.append(h)

    for key,i in indices.items():
        available = []
        for size in range(1,len(key)):
            for tail in combinations(key[1:],size-1):
                left = (key[0],)+tail
                right = tuple(t for t in key if t not in left)
                right,sign = canonical(right)
                recipe = (key,left,right,sign)
                choice = len(universe)+len(recipes)
                recipes.append(recipe)
                available.append((choice,1))
                for child in (left,right):
                    if len(child)>1:
                        constrain([(choice,1),(indices[child],-1)],-np.inf,0)
        constrain(available+[(i,-1)],0,0)

    n = len(universe) + len(recipes)
    row = [i for i,terms in enumerate(rows) for _ in terms]
    col = [j for terms in rows for j,_ in terms]
    val = [c for terms in rows for _,c in terms]
    costs = np.r_[np.ones(len(universe)), np.zeros(len(recipes))]
    lb = np.zeros(n)
    for key in targets:
        if len(key)>1:
            lb[indices[key]] = 1
    matrix = coo_matrix((val,(row,col)),shape=(len(rows),n)).tocsc()
    solve = milp(costs, integrality=np.ones(n), bounds=Bounds(lb,1),
                 constraints=LinearConstraint(matrix,low,high),
                 options={"mip_rel_gap":0.0,"time_limit":10})
    assert solve.x is not None, solve.message
    chosen = {key:(left,right,sign)
              for (key,left,right,sign),x in zip(recipes,solve.x[len(universe):]) if x > 0.5}
    for key,(left,right,sign) in chosen.items():
        assert sorted(key)==sorted((*left,*(sign*t for t in right)))
        assert all(len(child)==1 or child in chosen for child in (left,right))
    assert all(len(key)==1 or key in chosen for key in targets)
    return chosen, (solve.status,solve.mip_dual_bound,len(chosen))


def packed_decoder(targets):
    """Minimize a positive subset DAG using only reusable intermediate sums."""
    from collections import Counter

    targets = set(map(tuple,targets))
    use = Counter(part for terms in targets for size in range(2,len(terms)+1)
                  for part in combinations(terms,size))
    universe = sorted({key for key,count in use.items() if count>1}|targets,
                      key=lambda key:(len(key),key))
    selected = {key:i for i,key in enumerate(universe)}
    calls = [(parent,child) for parent in universe for child in universe
             if len(child)<len(parent) and set(child)<=set(parent)]
    called = {call:len(universe)+i for i,call in enumerate(calls)}
    n = len(universe)+len(calls)
    constraints = []

    for parent,child in calls:
        constraints.append([(called[parent,child],1),(selected[child],-1)])
    for parent in universe:
        for atom in parent:
            entries = [(called[p,c],1) for p,c in calls if p==parent and atom in c]
            if entries:
                constraints.append(entries+[(selected[parent],-1)])

    row = [i for i,terms in enumerate(constraints) for _ in terms]
    col = [j for terms in constraints for j,_ in terms]
    val = [c for terms in constraints for _,c in terms]
    matrix = coo_matrix((val,(row,col)),shape=(len(constraints),n)).tocsc()
    costs = [len(key)-1 for key in universe] + [1-len(c) for _,c in calls]
    low = [int(key in targets) for key in universe] + [0]*len(calls)
    result = milp(costs,integrality=np.ones(n),bounds=Bounds(low,1),
                  constraints=LinearConstraint(matrix,-np.inf,0),
                  options={"mip_rel_gap":0.0,"time_limit":10})
    assert result.x is not None, result.message

    chosen = {}
    for key in universe:
        if result.x[selected[key]]<0.5:
            continue
        parts = [c for p,c in calls if p==key and result.x[called[p,c]]>0.5]
        covered = {atom for part in parts for atom in part}
        assert len(covered) == sum(map(len,parts))
        parts.extend((i,) for i in key if i not in covered)
        assert len(parts)>1
        current = parts[0]
        for part in parts[1:]:
            combined = tuple(sorted(current+part))
            if combined not in chosen:
                chosen[combined] = (current,part,1)
            current = combined
        assert current==key
    assert all(t in chosen for t in targets)
    assert all(len(child)==1 or child in chosen for left,right,_ in chosen.values()
               for child in (left,right))
    assert len(chosen)<=round(result.fun)
    return chosen, (result.status,result.mip_dual_bound,len(chosen))
