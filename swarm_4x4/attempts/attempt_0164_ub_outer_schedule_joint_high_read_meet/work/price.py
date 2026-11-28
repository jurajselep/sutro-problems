from collections import Counter
from hashlib import sha256
import inspect, json, pathlib, sys
w=pathlib.Path(__file__).resolve().parent;sys.path.insert(0,str(next(w.parents[1].glob('attempt_0139_*/work'))))
from panels import ea
from certify_panels import lower_bound
def readcuts(text):
    lines=text.splitlines()
    ops=[(s.split()[0],list(map(int,s.split()[1].split(',')[1:]))) for s in lines[1:-1]]
    out=[int(v) for v in lines[-1].split(',')]
    return {str(t):sum(sum(v>t for v in vs) for _,vs in ops)+sum(v>t for v in out) for t in [4,9,16,25,36]}
# Reuse the incumbent interval model, changing only the optimization objective.
# Every resulting allocation is emitted and repriced by the canonical scorer.
source=inspect.getsource(ea.solve_tier_exact)
before='    reads_arr = np.asarray(reads, dtype=np.float64)'
assert source.count(before)==1
source=source.replace(before,'    tier_costs[5:] += high_penalty\n'+before)
context=dict(vars(ea));exec(source,context);weighted=context['solve_tier_exact']
weighted_rows=[]
control=(w/'control.ir').read_text();canonical,_=ea.parse_ir_to_ssa(control)
cases=sorted(w.glob('rank_*.ir'))+[w/'best.ir',w/'low_r25.ir'];seen=set();results=[];win=(10000,10000,None);low=(10000,10000,None)
for p in cases:
    ir=p.read_text();seed_cost=ea.verify_and_score_ir(ir);trace,_=ea.parse_ir_to_ssa(ir)
    if trace==canonical:continue
    sig=repr((tuple(trace.ops),trace.outputs))
    if sig in seen:continue
    seen.add(sig)
    alloc,cost,exact=ea.solve_tier_exact(trace,max_tier=8,time_limit=1.5)
    assert alloc and exact, (cost,exact)
    exact_ir=ea.emit_ir_from_ssa(trace,alloc)
    assert ea.verify_and_score_ir(exact_ir)==cost
    hi=readcuts(exact_ir)['25']
    if (cost,hi)<win[:2]:
        win=(cost,hi,p.name)
        (w/'winner.ir').write_text(exact_ir)
    for name,detail,score in [('native',ir,seed_cost),('exact',exact_ir,cost)]:
        h=readcuts(detail)['25']
        if (h,score)<low[:2]:
            low=(h,score,p.name+'/'+name)
            (w/'min-r25.ir').write_text(detail)
    for penalty in (2,16):
        context['high_penalty']=penalty
        other,_,_=weighted(trace,max_tier=8,time_limit=1)
        if not other:continue
        physical=ea.emit_ir_from_ssa(trace,other);real=ea.verify_and_score_ir(physical)
        cut=readcuts(physical)['25'];weighted_rows.append((penalty,real,cut))
        if (cut,real)<low[:2]:
            low=(cut,real,p.name+'/penalty'+str(penalty));(w/'min-r25.ir').write_text(physical)
    results.append((p.name,seed_cost,cost,hi))
assert results
final=(w/'winner.ir').read_text();tr,_=ea.parse_ir_to_ssa(final)
floor=lower_bound(tr);assert floor==win[0]
out=dict(unique_fixed_traces=len(seen),canonical_control=ea.verify_and_score_ir(control),cost_r25_source=win,
   r25_cost_source=low,winner_unlimited_tier_dual_floor=floor,control_cuts=readcuts(control),winner_cuts=readcuts(final),
   weighted_trials=len(weighted_rows), weighted_R25=Counter(q for _,_,q in weighted_rows), minimum_r25_cuts=readcuts((w/'min-r25.ir').read_text()),exact_layout_costs=Counter(v[2] for v in results),pairs=results)
(w/'pricing.json').write_text(json.dumps(out,indent=2)+'\n')
print({k:v for k,v in out.items() if k!='pairs'})
