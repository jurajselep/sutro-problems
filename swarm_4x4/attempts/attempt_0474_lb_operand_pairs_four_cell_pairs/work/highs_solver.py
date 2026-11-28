"""Pass the exact linear tier model to HiGHS for an independent solve."""
import warnings

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix

def optimize(model, seconds, relaxed=False):
    proto = model.proto
    variables = len(proto.variables)
    rows, cols, vals, lb, ub = [], [], [], [], []
    for k,c in enumerate(proto.constraints):
        if c.has_exactly_one():
            indices = list(c.exactly_one.literals)
            coefficients = [1]*len(indices)
            low, high = 1, 1
            assert all(i>=0 for i in indices)
        else:
            assert c.has_linear() and not c.enforcement_literal
            indices = list(c.linear.vars)
            coefficients = list(c.linear.coeffs)
            low, high = c.linear.domain
        cols.extend(indices)
        rows.extend([k]*len(indices))
        vals.extend(coefficients)
        lb.append(low if low > -(1<<62) else -np.inf)
        ub.append(high if high < (1<<62) else np.inf)
    matrix = coo_matrix((vals,(rows,cols)),shape=(len(lb),variables)).tocsc()
    objective = np.zeros(variables)
    objective[list(proto.objective.vars)] = list(proto.objective.coeffs)
    with warnings.catch_warnings():
        warnings.filterwarnings('ignore', message='Unrecognized options detected')
        return milp(objective, integrality=None if relaxed else np.ones(variables), bounds=Bounds(0,1),
                    constraints=LinearConstraint(matrix,lb,ub),
                    options={'time_limit':seconds, 'mip_rel_gap':0,'threads':1})

def dual_bound(model, seconds, certificate=None, expose_solution=False):
    """Return a lower bound with an exact integer evaluation of the dual."""
    from scipy.optimize import linprog
    proto = model.proto
    rows, cols, vals, upper = [], [], [], []
    n = len(proto.variables)
    assert proto.objective.offset == 0 and proto.objective.scaling_factor == 1
    for c in proto.constraints:
        if c.has_exactly_one():
            ix = list(c.exactly_one.literals)
            coeff = [1]*len(ix)
            lo, hi = 1, 1
            assert all(i>=0 for i in ix)
        else:
            assert c.has_linear() and not c.enforcement_literal
            ix = list(c.linear.vars)
            coeff = list(c.linear.coeffs)
            lo, hi = c.linear.domain
        for sign,rhs in ((1,hi),(-1,-lo)):
            if rhs >= 1<<62:
                continue
            rows.extend([len(upper)]*len(ix))
            cols.extend(ix)
            vals.extend(sign*a for a in coeff)
            upper.append(rhs)
    mat = coo_matrix((np.array(vals,dtype=np.int64),(rows,cols)),
                     shape=(len(upper),n)).tocsr()
    cost = np.zeros(n,dtype=np.int64)
    cost[list(proto.objective.vars)] = list(proto.objective.coeffs)
    scale = 10**6
    if certificate is None:
        with warnings.catch_warnings():
            warnings.filterwarnings('ignore',message='Unrecognized options detected')
            result = linprog(cost,A_ub=mat,b_ub=upper,bounds=(0,1),method='highs',
                             options={'time_limit':seconds,'threads':1})
        if result.status != 0:
            return None,None
        y = np.minimum(np.rint(result.ineqlin.marginals*scale),0).astype(np.int64)
        certificate = [(int(i),int(y[i])) for i in y.nonzero()[0]]
    else:
        y = np.zeros(len(upper),dtype=np.int64)
        for i,v in certificate:
            assert 0<=i<len(y) and -10**9<=v<=0 and y[i]==0
            y[i] = v
    # y <= 0 makes y*(Ax) >= y*upper. Take the minimum
    # of the remaining linear function over the unit box.
    assert len(vals)*max(map(abs,vals),default=1)*max(abs(y),default=0) < 1<<62
    assert sum(map(abs,upper))*max(abs(y),default=0) < 1<<62
    numerator = sum(int(a)*int(b) for a,b in zip(upper,y,strict=True))
    numerator += sum(map(int,np.minimum(scale*cost - mat.T@y,0)))
    bound = -(-numerator//scale)
    if expose_solution:
        return bound,certificate,result.x
    return bound,certificate
