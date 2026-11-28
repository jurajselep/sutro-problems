"""Resolve unresolved fixed-trace allocations with the target cost as a hard constraint."""
from pathlib import Path
import sys

from ortools.sat.python import cp_model
from dual import ea, solve


for log in sys.argv[1:]:
    for row in Path(log).read_text().splitlines():
        if not row.endswith('unproved'):
            continue
        name, seed_cost, _, _ = row.split()
        pg, phys = ea.parse_ir_to_ssa(Path(name).read_text())
        lb, _, lp = solve(pg,list(range(len(pg.ops))))
        if lb>665*256:
            print(name,'excluded by checked dual',lb/256,flush=True)
            continue
        n,b,e,reads,cliques,_ = ea.extract_liveness_and_cliques(pg)
        model=cp_model.CpModel()
        tiers=[[model.new_bool_var(f'v{v}t{t+1}') for t in range(8)] for v in range(n)]
        for v in range(n):
            model.add_exactly_one(tiers[v])
            for t in range(8):
                model.add_hint(tiers[v][t],int(ea.addr_cost(phys[v])==t+1))
        for clique in cliques:
            for t in range(8):
                if len(clique)>2*t+1:
                    model.add(sum(tiers[v][t] for v in clique)<=2*t+1)
        obj = sum((t+1)*reads[v]*tiers[v][t] for v in range(n) for t in range(8))
        model.add(obj<=665)
        model.minimize(obj)
        solver=cp_model.CpSolver()
        solver.parameters.max_time_in_seconds=8
        solver.parameters.num_workers=1
        solver.parameters.random_seed=61
        status=solver.solve(model)
        print(name,lb/256,lp.fun,solver.status_name(status),flush=True)
        if status in (cp_model.OPTIMAL,cp_model.FEASIBLE):
            selected=[next(t+1 for t,x in enumerate(xs) if solver.value(x)) for xs in tiers]
            ir=ea.emit_ir_from_ssa(pg,ea.color_tiers_fast(n,b,e,reads,selected))
            score=ea.verify_and_score_ir(ir)
            assert score<=665
            Path('work/resolved_witness.ir').write_text(ir)
            print('witness',score,flush=True)
            raise SystemExit
