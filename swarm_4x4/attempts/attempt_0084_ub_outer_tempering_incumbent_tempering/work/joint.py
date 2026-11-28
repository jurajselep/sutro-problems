from search import *
from ortools.sat.python import cp_model
import json

def joint(tile_idx,kind,config,band,seconds,mode,seed):
    flips, preferred, routes=json.loads(Path(config).read_text())
    tile=sorted(tiles,key=lambda t:max(t[3])-min(t[3]))[tile_idx]
    old,tile_ops,_=prepare(tile,flips,kind)
    raw=schedule(old,tile_ops,preferred,{(v,s):r for v,s,r in routes},canonical=False)
    prog=canonicalize_ssa(raw)
    needed=set(raw.outputs)
    kept=[]
    for op in reversed(raw.ops):
        if op.dest in needed:
            kept.append(op)
            needed.update(op.srcs)
    tagged=list(reversed(kept))
    tile_values={op.dest for op in tile_ops}
    movable=set(tile_values)
    if mode=='context':
        for op in tagged:
            if op.code=='copy' or any(s in tile_values for s in op.srcs):
                movable.add(op.dest)
    assign,score,exact=solve_tier_exact(prog,time_limit=5)
    assert assign
    print('seed',score,exact,'movable',len(movable),flush=True)
    model=cp_model.CpModel()
    n=len(prog.ops)
    positions=[model.new_int_var(max(1,i-band),min(n,i+band),f'p{i}') for i in range(1,n+1)]
    model.add_all_different(positions)
    backbone=[p for p,op in zip(positions,tagged) if op.dest not in movable]
    for x,y in zip(backbone,backbone[1:]):
        model.add(x<y)
    uses=[[] for _ in range(32+n)]
    births=[0]*32+positions
    for op,p in zip(prog.ops,positions):
        for s in op.srcs:
            uses[s].append(p)
            if s>=32:
                model.add(births[s]<p)
    for o in prog.outputs:
        uses[o].append(n+1)
    obj=[]
    intervals=[[] for _ in range(7)]
    tier_bits=[]
    _,_,seed_ends,_,_,_=extract_liveness_and_cliques(prog)
    for v,(start,readers) in enumerate(zip(births,uses)):
        if not readers:
            tier_bits.append(None)
            continue
        if n+1 in [r for r in readers if isinstance(r,int)]:
            end=n+1
        elif len(readers)==1:
            end=readers[0]
        else:
            end=model.new_int_var(1,n,f'e{v}')
            model.add_max_equality(end,readers)
            model.add_hint(end,seed_ends[v])
        span=model.new_int_var(1,n+1,f'l{v}')
        model.add(span==end-start)
        model.add_hint(span,seed_ends[v]-max(0,v-31))
        bits=[model.new_bool_var(f't{v}_{t}') for t in range(1,8)]
        tier_bits.append(bits)
        model.add_exactly_one(bits)
        for idx,b in enumerate(bits):
            model.add_hint(b,int(addr_cost(assign[v])==idx+1))
            obj.append(len(readers)*(idx+1)*b)
            intervals[idx].append(model.new_optional_interval_var(start,span,end,b,f'i{v}_{idx}'))
    for idx,ivs in enumerate(intervals):
        model.add_cumulative(ivs,[1]*len(ivs),2*idx+1)
    for i,p in enumerate(positions,1):
        model.add_hint(p,i)
    total=sum(obj)
    model.add(total<=score)
    model.minimize(total)
    class Save(cp_model.CpSolverSolutionCallback):
        def on_solution_callback(self):
            order=sorted(range(n),key=lambda i:self.value(positions[i]))
            new=canonicalize_ssa(SSAProgram([prog.ops[i] for i in order],prog.outputs))
            perm=list(range(32))+[i+32 for i in order]
            tiers=[next((j+1 for j,b in enumerate(tier_bits[v]) if self.value(b)),7) if tier_bits[v] else 7 for v in perm]
            nv,birth,end,reads,_,_=extract_liveness_and_cliques(new)
            out=emit_ir_from_ssa(new,color_tiers_fast(nv,birth,end,reads,tiers))
            cost=verify_and_score_ir(out)
            assert cost==round(self.objective_value)
            Path(f'work/joint_{seed}.ir').write_text(out)
            print('witness',cost,round(self.wall_time,3),self.best_objective_bound,flush=True)
    solver=cp_model.CpSolver()
    solver.parameters.max_time_in_seconds=seconds
    solver.parameters.num_search_workers=2
    solver.parameters.random_seed=seed
    result=solver.solve(model,Save())
    print(solver.status_name(result),solver.objective_value,solver.best_objective_bound,flush=True)

if __name__=='__main__':
    tile,kind,config,band,seconds,mode,seed=sys.argv[1:]
    joint(int(tile),kind,config,int(band),float(seconds),mode,int(seed))
