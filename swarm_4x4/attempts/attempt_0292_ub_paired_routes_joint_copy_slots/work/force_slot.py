import inspect
from scipy.sparse import vstack

def allocator(ea):
    source = inspect.getsource(ea.solve_tier_exact)
    source = source.replace('time_limit: float = 0.35,',
                            'time_limit: float = 0.35, eligible=(),')
    old = '    # Stage 1: Exact continuous LP relaxation'
    extra = '''    if eligible:
        col = [v * nT for v in eligible]
        row = coo_matrix(([-1.0] * len(col), ([0] * len(col), col)),
                         shape=(1, nX)).tocsc()
        A_ub = row if A_ub is None else vstack([A_ub, row], format="csc")
        b_ub = np.append(b_ub, -1.0)
    
'''
    assert source.count(old) == 1
    ns = dict(vars(ea))
    exec(source.replace(old, extra + old), ns)
    return ns['solve_tier_exact']
