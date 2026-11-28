"""Select one admissible route per value using the HiGHS integral master."""
import json

import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp

from search_scipy import N, T, W, ea


def select(model, cap, label, admissible, seconds=15):
    ids = np.array([i for i,(root,route) in enumerate(model.columns)
                    if admissible(root,route)], dtype=int)
    matrix = model.matrix()[:,ids]
    copies = np.asarray(matrix[N+model.cuts*T:].sum(axis=0)).ravel()
    costs = np.asarray(model.costs)[ids]
    lower = np.r_[np.ones(N),model.price_required]
    upper = np.r_[np.ones(N),model.cap]
    result = milp(
        costs,integrality=np.ones(len(ids)),bounds=Bounds(0,1),
        constraints=[LinearConstraint(matrix,lower,upper),LinearConstraint(costs,-np.inf,cap)],
        options={'time_limit':seconds,'threads':1,'mip_rel_gap':0},
    )
    print('HiGHS integral',label,result.status,result.fun,len(ids),flush=True)
    if result.x is None:
        return
    choice = np.rint(result.x).astype(int)
    assert np.all(np.abs(result.x-choice)<1e-5)
    usage = matrix@choice
    assert np.all((lower <= usage) & (usage <= upper))
    chosen = [model.columns[i] for i in ids[choice==1]]
    text = model.emit(chosen)
    score = ea.verify_and_score_ir(text)
    assert score == costs@choice <= cap
    (W/f'{label}_budget_{score}.ir').write_text(text)
    (W/f'{label}_routes.json').write_text(json.dumps(
        [{'root':int(r),'tiers':list(path)} for r,path in chosen])+'\n')
    print('emitted',label,score,int(copies@choice),flush=True)
    return score
