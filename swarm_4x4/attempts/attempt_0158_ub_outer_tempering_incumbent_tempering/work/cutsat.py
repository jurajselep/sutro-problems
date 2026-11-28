"""Optimize tile-operation placement at several noncontiguous live cuts."""
from tile import *
from search import (parse_ir_to_ssa, addr_cost, extract_liveness_and_cliques,
                    color_tiers_fast, emit_ir_from_ssa)
from ortools.sat.python import cp_model

def solve(tile_index, path, focus, seed, seconds):
    prog,physical=parse_ir_to_ssa(Path(path).read_text())
    count=len(prog.ops)
    readers=[[] for _ in range(32+count)]
    for op in prog.ops:
        for src in op.srcs:
            readers[src].append(op.dest-31)
    for v in prog.outputs:
        readers[v].append(count+1)

    affected={prog.outputs[sem[r][1]] for r in tiles[tile_index][3]}
    for op in reversed(prog.ops):
        if op.dest in affected:
            affected.update(op.srcs)

    old_cost=verify_and_score_ir(Path(path).read_text())
    print('seed',old_cost,'focus',focus,flush=True)
    model=cp_model.CpModel()
    movable=set()
    for op in prog.ops:
        if op.dest in affected:
            if focus=='lin' and op.code not in ('copy','mul'):
                movable.add(op.dest-31)
            if focus=='tile' and op.code!='copy':
                movable.add(op.dest-31)
    ranges=[]
    for i in range(1,count+1):
        dist=min(abs(i-j) for j in movable)
        radius=(7 if focus=='lin' else 4) if dist==0 else 2 if dist<=2 else 0
        ranges.append((max(1,i-radius),min(count,i+radius)))
    time=[0]+[model.new_int_var(a,b,f'p{i}') for i,(a,b) in enumerate(ranges,1)]+[count+1]
    model.add_all_different(time[1:-1])
    fixed=[i for i in range(1,count+1) if i not in movable]
    for i,j in zip(fixed,fixed[1:]):
        model.add(time[i]<time[j])
    for i in range(1,count+1):
        model.add_hint(time[i],i)

    lives=[[] for _ in range(7)]
    assignments=[]
    objective=[]
    for v,uses in enumerate(readers):
        birth_i=max(0,v-31)
        birth=time[birth_i]
        for u in uses:
            model.add(birth<time[u])
        if len(uses)==1 or count+1 in uses:
            end=time[max(uses)]
        else:
            end=model.new_int_var(max(ranges[u-1][0] for u in uses),count+1,f'end{v}')
            model.add_max_equality(end,[time[u] for u in uses])
            model.add_hint(end,max(uses))
        duration=model.new_int_var(1,count+1,f'd{v}')
        model.add(duration==end-birth)
        model.add_hint(duration,max(uses)-birth_i)
        tier=addr_cost(physical[v])
        # Values outside every movable neighborhood keep their seed tier.
        active=any(birth_i <= j+4 and max(uses) >= j-4 for j in movable)
        choices=[]
        for k in range(1,8):
            allowed=active or tier==k
            if not allowed:
                continue
            selected=model.new_bool_var(f'a{v}t{k}')
            model.add_hint(selected,int(tier==k))
            choices.append((k,selected))
            objective.append(len(uses)*k*selected)
            lives[k-1].append(model.new_optional_interval_var(birth,duration,end,selected,f'iv{v}t{k}'))
        model.add_exactly_one(x for _,x in choices)
        assignments.append(choices)
    for i,intervals in enumerate(lives):
        model.add_cumulative(intervals,[1]*len(intervals),2*i+1)
    total=sum(objective)
    model.add(total<=old_cost)
    model.minimize(total)

    class Witness(cp_model.CpSolverSolutionCallback):
        def on_solution_callback(self):
            order=sorted(range(1,count+1),key=lambda i:self.value(time[i]))
            q=canonicalize_ssa(SSAProgram([prog.ops[i-1] for i in order],prog.outputs))
            tiers=[next(k for k,s in assignments[v] if self.value(s)) for v in (*range(32),*(i+31 for i in order))]
            n,b,e,r,_,_ = extract_liveness_and_cliques(q)
            ir=emit_ir_from_ssa(q,color_tiers_fast(n,b,e,r,tiers))
            score=verify_and_score_ir(ir)
            assert score==round(self.objective_value)
            print('witness',score,round(self.wall_time,2),self.best_objective_bound,flush=True)
            if score<old_cost:
                Path(f'work/cutsat{seed}.ir').write_text(ir)

    solver=cp_model.CpSolver()
    solver.parameters.num_search_workers=1
    solver.parameters.random_seed=seed
    solver.parameters.max_time_in_seconds=seconds
    status=solver.solve(model,Witness())
    print('done',solver.status_name(status),solver.objective_value,solver.best_objective_bound,flush=True)

if __name__=='__main__':
    solve(int(sys.argv[1]),sys.argv[2],sys.argv[3],int(sys.argv[4]),float(sys.argv[5]))
