"""Continuous relaxation and integer-arithmetic replay of tier/path prices."""
from collections import Counter

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def restrict_with_prices(model, cap, seconds, method):
    proto = model.proto
    cost = np.zeros(len(proto.variables),dtype=np.int64)
    objective = proto.objective
    assert objective.scaling_factor == 1
    for index,value in zip(objective.vars,objective.coeffs):
        cost[index] = value
    low,high = (np.array(x,dtype=np.int64) for x in zip(*(v.domain for v in proto.variables)))
    rows = {kind: ([],[],[],[]) for kind in ('eq','ub')}

    def row(kind, columns, coeffs, rhs, sign=1):
        ix,jx,data,values = rows[kind]
        ix.extend([len(values)]*len(columns))
        jx.extend(columns)
        data.extend(sign*v for v in coeffs)
        values.append(sign*rhs)

    ref = {}
    for ci, con in enumerate(proto.constraints):
        if con.has_exactly_one() or con.has_at_most_one():
            kind = 'eq' if con.has_exactly_one() else 'ub'
            literals = list((con.exactly_one if kind == 'eq' else con.at_most_one).literals)
            assert all(i>=0 for i in literals)
            if kind == 'ub':
                ref[ci] = len(rows['ub'][3])
            row(kind,literals,[1]*len(literals),1)
        else:
            assert con.has_linear()
            expr = con.linear
            a,b = expr.domain
            columns, coeffs = list(expr.vars),list(expr.coeffs)
            if a==b:
                row('eq',columns,coeffs,a)
            else:
                if b < 1<<60:
                    ref[ci] = len(rows['ub'][3])
                    row('ub',columns,coeffs,b)
                if a > -(1<<60):
                    row('ub',columns,coeffs,a,-1)

    def matrix(kind):
        i,j,data,rhs = rows[kind]
        return coo_matrix((data,(i,j)),shape=(len(rhs),len(cost)),dtype=np.int64).tocsc(), np.array(rhs,dtype=np.int64)

    eq,b_eq = matrix('eq')
    ub,b_ub = matrix('ub')
    res = linprog(cost,A_ub=ub,b_ub=b_ub,A_eq=eq,b_eq=b_eq,
                  bounds=np.column_stack((low,high)), method=method,
                  options={'time_limit':seconds})
    if not res.success:
        print('LP',res.status,res.message,flush=True)
        return False,None
    scale = 10**6
    q = np.rint(res.eqlin.marginals*scale).astype(np.int64)
    r = np.minimum(np.rint(res.ineqlin.marginals*scale).astype(np.int64),0)
    reduced = cost*scale - eq.T@q - ub.T@r
    bound = int(b_eq@q + b_ub@r + np.where(reduced>=0,low,high)@reduced)
    print('LP',res.fun,'replayed bound',bound,'scale',scale,flush=True)
    dual = (scale,{ci:-int(r[i]) for ci,i in ref.items() if r[i]})
    if bound > cap*scale:
        return True,dual
    fixed = Counter()
    for i,value in enumerate(reduced):
        if not value:
            continue
        distance = (cap*scale-bound)//abs(int(value))
        if distance >= high[i]-low[i]:
            continue
        x = model.get_int_var_from_proto_index(i)
        limit = (x <= int(low[i]+distance)) if value>0 else (x >= int(high[i]-distance))
        model.add(limit)
        fixed['path' if x.name.startswith('path_') else 'tier',distance] += 1
    print('priced limits',dict(fixed),flush=True)
    return False,dual
