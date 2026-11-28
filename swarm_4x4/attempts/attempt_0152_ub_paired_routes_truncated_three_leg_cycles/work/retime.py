from itertools import permutations
from collections import Counter
from hashlib import sha256
import json,sys,time
from pathlib import Path
w=Path(__file__).resolve().parent;sys.path.insert(0,str(next(w.parents[1].glob('attempt_0139_*/work'))))
from panels import ea
from certify_panels import lower_bound

def reshape(pr, cell):
    sem=ea.decompile_semantics(pr)
    ids=[op.dest for op in pr.ops if op.code=='add' and sem[op.dest][1]==cell]
    leaves=[op.dest for op in pr.ops if op.code=='mul' and sem[op.dest][1]==cell]
    assert len(ids)==3 and len(leaves)==4
    pos={op.dest:i for i,op in enumerate(pr.ops)}
    seen=set()
    for p in permutations(leaves):
        a,b,c,d=p
        if a>b:continue
        for balanced in (True,False):
            inputs=[(a,b),(c,d) if balanced else (ids[0],c),(ids[0],ids[1]) if balanced else (ids[1],d)]
            key=tuple(tuple(sorted(pair)) for pair in inputs)
            if key in seen:continue
            seen.add(key)
            # Produce each add at the first ready point, existing incumbent
            # point, or a mixed choice; copies and products stay in fixed order.
            for modes in [(0,0,0),(1,1,1),(0,1,0),(1,0,1),(0,0,1)]:
                delayed=[];ops=[];done=set(range(32));requested={}
                for i,(value,opsrc) in enumerate(zip(ids,inputs)):
                    requested[value]=ea.SSAOp('add',value,opsrc)
                for tick,op in enumerate(pr.ops):
                    if op.dest not in ids:ops.append(op);done.add(op.dest)
                    for i,add in enumerate(requested.values()):
                        if add.dest not in done and (not modes[i] or tick>=pos[add.dest]) and all(s in done for s in add.srcs):
                            ops.append(add);done.add(add.dest)
                assert all(v in done for v in ids)
                yield ea.canonicalize_ssa(ea.SSAProgram(ops,pr.outputs))

def slides(pr,cell):
    sem=ea.decompile_semantics(pr)
    for j,op in enumerate(pr.ops):
        if op.code!='add' or sem[op.dest][1]!=cell:continue
        rest=pr.ops[:j]+pr.ops[j+1:]
        lo=max((i+1 for i,other in enumerate(rest) if other.dest in op.srcs),default=0)
        hi=min((i for i,other in enumerate(rest) if op.dest in other.srcs),default=len(rest))
        pos=sorted(set(range(max(j-5,lo),min(hi,j+5)+1))|{lo,hi})
        for gap in pos:
            if gap!=j:yield ea.canonicalize_ssa(ea.SSAProgram(rest[:gap]+[op]+rest[gap:],pr.outputs))

def main():
    start=time.monotonic();sec=70
    pre,_=ea.parse_ir_to_ssa((w/'control.ir').read_text());sem=ea.decompile_semantics(pre)
    pairs=json.loads((w/'outcome.json').read_text())['move']['pairs']
    touched=sorted({sem[val][1] for pair in pairs for val in pair})
    pr,_=ea.parse_ir_to_ssa((w/'pre_tree_674.ir').read_text())
    root=pr; best=ea.verify_and_score_ir((w/'pre_tree_674.ir').read_text());seen=set();stats=Counter();history=[]
    for sweep in range(4):
        improved=False
        for cell in touched:
            frozen=root
            for lever in (reshape, slides):
                for trial in lever(frozen,cell):
                    if time.monotonic()-start>sec:break
                    key=sha256(repr((tuple(trial.ops),trial.outputs)).encode()).digest()
                    if key in seen:continue
                    seen.add(key);stats[lever.__name__]+=1
                    placement,cost,exact=ea.solve_tier_exact(trial,max_tier=8,cutoff=best,time_limit=.8)
                    if placement and cost<best:
                        witness=ea.emit_ir_from_ssa(trial,placement)
                        assert ea.verify_and_score_ir(witness)==cost
                        assert ea.verify_classical_ssa(trial)
                        (w/'best_orbit.ir').write_text(witness)
                        history.append((sweep,cell,lever.__name__,cost))
                        best=cost;root=trial;improved=True
                        print('record',history[-1],flush=True)
        if not improved or time.monotonic()-start>sec:break
    actual=ea.verify_and_score_ir((w/'best_orbit.ir').read_text());assert actual==best
    res=dict(seconds=round(time.monotonic()-start,3),touched=touched,unique=len(seen),stats=stats,history=history,best=best)
    print(res);(w/'retime.json').write_text(json.dumps(res,indent=2)+'\n')
if __name__=='__main__':main()
