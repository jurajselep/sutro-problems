"""Pass the exact linear tier model to HiGHS for an independent solve."""
import warnings

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix

def optimize(model, seconds):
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
        return milp(objective, integrality=np.ones(variables), bounds=Bounds(0,1),
                    constraints=LinearConstraint(matrix,lb,ub),
                    options={'time_limit':seconds, 'mip_rel_gap':0,'threads':1})
