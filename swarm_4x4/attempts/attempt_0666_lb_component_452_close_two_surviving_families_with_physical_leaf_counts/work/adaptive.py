"""Branch on a disjunction only when the current relaxed witness violates it."""
from pathlib import Path
from time import perf_counter
import json,sys
w=Path(__file__).resolve().parent
prefix=(w/'arith.py').read_text().split('def solve(')[0]
exec(prefix)
choices[2:4]=['a2','a3']
policy=int(sys.argv[1])
calls=0
def branch(text,proof):
    return [text+proof[0]]+[' '*len(text)+s for s in proof[1:]]
def solve(env,remaining,depth=0):
    global calls
    calls+=1
    if calls>9500 or depth>62:raise RuntimeError(('tree budget',calls,depth))
    M=np.array(list(env.values()))
    sol=linprog(np.zeros(lp.N),A_ub=-M[:,:-1],b_ub=M[:,-1],bounds=(None,None),method='highs')
    if sol.status==2:return ['have impossible := '+combine(lp.subset_certificate(env)), 'omega']
    assert sol.success
    point=np.append(sol.x,1)
    fractions=[i for i,x in enumerate(sol.x) if abs(x-round(x))>1e-6]
    bad=[]
    for g in remaining:
        losses=[max(0,-min(np.dot(coeff,point) for coeff in opt.values())) for opt in cases[g]]
        if min(losses)>1e-6:bad.append((min(losses),g))
    if bad and (policy!=2 or not fractions or depth%3==0):
        group=max(bad)[1] if policy!=1 else min(bad,key=lambda q:len(cases[q[1]]))[1]
        result=[f'rcases {choices[group]} with {patterns[group]}']
        for opt in cases[group]:
            result.extend(branch('· ',solve(env|opt,remaining-{group},depth+1)))
        return result
    if not fractions:
        triple=tuple(round(sol.x[i]) for i in (7,14,0))
        allowed=[(39,44,1),(40,43,2)]
        if triple not in allowed:raise RuntimeError(('integer witness',triple,sol.x))
        for i,value in zip((7,14,0),triple):
            if 'done'+str(i) in env:continue
            v=lp.variables[i];name=names[i];below='awayL'+str(depth);above='awayH'+str(depth);lo='done'+str(i);hi='stop'+str(i)
            bottom=solve(env|{below:value-1-v},remaining,depth+1)
            top=solve(env|{above:v-value-1},remaining,depth+1)
            same=solve(env|{lo:v-value,hi:value-v},remaining,depth+1)
            return [f'by_cases {below} : {name} ≤ {value-1}',*branch('· ',bottom),
                    f'· by_cases {above} : {value+1} ≤ {name}',*branch('  · ',top),
                    f'  · have {hi} : {name} ≤ {value} := by omega',f'    have {lo} : {value} ≤ {name} := by omega',*['    '+s for s in same]]
        side='inl' if triple==allowed[0] else 'inr'
        return [f'exact forbidden (Or.{side} ⟨by omega,by omega,by omega⟩)']
    idx=max(fractions,key=lambda i:(i in (0,7,13,14),abs(sol.x[i]-round(sol.x[i]))))
    v=lp.variables[idx];q=floor(sol.x[idx]);lo='cutL'+str(depth);hi='cutH'+str(depth);n=names[idx]
    return [f'by_cases {lo} : {n} ≤ {q}',*branch('· ',solve(env|{lo:q-v},remaining,depth+1)),
            f'· have {hi} : {q+1} ≤ {n} := by omega',*['  '+s for s in solve(env|{hi:v-q-1},remaining,depth+1)]]
start=perf_counter()
body=solve(rows,set(range(len(cases))))
original=(w/'exhaustive.lean').read_text()
prefix=original.split('  rcases qsplit with')[0]
suffix='private theorem shallow451'+original.split('private theorem shallow451')[1]
out=prefix+'\n'.join('  '+s for s in body)+'\n'+suffix
(w/f'adaptive-{policy}.lean').write_text(out)
print(json.dumps(dict(policy=policy,nodes=calls,lines=len(out.splitlines()),bytes=len(out.encode()),seconds=perf_counter()-start)),flush=True)
