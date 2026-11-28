from lp import *
def compressed(v):
    a,b,labels=matrices(v)
    model=cp_model.CpModel();x=[model.new_int_var(0,v[1],'') for _ in range(a.shape[1])]
    for row,rhs in zip(a,b):model.add(sum(int(row[j])*x[j] for j in np.flatnonzero(row))<=int(rhs))
    cp=cp_model.CpSolver();cp.parameters.num_search_workers=1;cp.parameters.max_time_in_seconds=2
    st=cp.solve(model)
    return cp.status_name(st)
if __name__=='__main__':
    vs=[json.loads(r) for r in (W/'lp.jsonl').read_text().splitlines()]
    for q in vs:
        if q['certificate']:continue
        v=q['case'];s=compressed(v)
        print(json.dumps(dict(case=v,status=s)),flush=True)
