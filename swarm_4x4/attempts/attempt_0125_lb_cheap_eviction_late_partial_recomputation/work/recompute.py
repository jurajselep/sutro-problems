"""Recompute any subset of the three high partials on adjusted partitions."""
from collections import defaultdict, Counter
from pathlib import Path
from itertools import product, combinations, permutations
import random,sys,time
w=Path(__file__).resolve().parent
old=next(w.parents[1].glob("attempt_0112_*"))/"work"
sys.path.insert(0,str(old));import probe
from probe import ea
probe.w=w
seed=(w/"control_r25_13.ir").read_text(); base,ad=ea.parse_ir_to_ssa(seed)
names=ea.decompile_semantics(base);ops=base.ops
targets=(0,2,9)
byname={tag:i for i,tag in names.items() if tag[0]=='C'}
raw={('A',i,k):4*i+k for i in range(4) for k in range(4)}|{('B',k,j):16+4*k+j for k in range(4) for j in range(4)}
orig=[[byname['C',c,1<<k] for k in range(3)] for c in targets]
pre=[byname['C',c,7] for c in targets]
late=[byname['C',c,15]-32 for c in targets]
rng=random.Random(12513)
created={};tested=Counter()
def build(specs):
    next_id = len(ops)+32
    inserts=defaultdict(list);rewrite={}
    def put(step,kind,srcs):
        nonlocal next_id
        node=ea.SSAOp(kind,next_id,tuple(srcs));next_id+=1
        inserts[step].append(node);return node.dest
    for oi,spec in enumerate(specs):
        if spec is None: continue
        # Production of selected terms may be separated from their recombination.
        anchor,term_step,mask,sources,order,relay=spec
        leaves=[]
        for k,existing in enumerate(orig[oi]):
            if not(mask>>k&1):leaves.append(existing);continue
            inputs=[]
            for j,src in enumerate(ops[existing-32].srcs):
                if sources>>(k*2+j)&1:src=raw[names[src]]
                if relay>>(k*2+j)&1:src=put(term_step,'copy',[src])
                inputs.append(src)
            leaves.append(put(term_step,'mul',inputs))
        a,b,c=(leaves[k] for k in order)
        p=put(anchor,'add',[a,b]);rewrite[pre[oi]]=put(anchor,'add',[p,c])
    result=[]
    for t,op in enumerate(ops):
        result.extend(inserts[t])
        result.append(ea.SSAOp(op.code,op.dest,tuple(rewrite.get(src,src) for src in op.srcs)))
    # After dead-code elimination, only computations that contribute to outputs remain.
    prog=ea.canonicalize_ssa(ea.SSAProgram(result,base.outputs))
    if any(s>=op.dest for op in prog.ops for s in op.srcs):return None
    return prog
best=13
probe.run(base,'baseline','exact original 13-read program');probe.seen.clear()
start=time.monotonic();stop=start+92
archive=[(None,None,None)]
def check(specs,kind):
    global best
    if time.monotonic()>stop: return
    pr=build(specs);tested['generated']+=1
    if pr is None: return
    key=hash(tuple((op.code,op.srcs) for op in pr.ops))
    if key in created:return
    score=probe.assign(pr)[0];created[key]=score;tested[kind]+=1
    if score<=best:
        if len(archive)<500 or rng.random()<.15:
            if len(archive)>=500:archive.pop(rng.randrange(1,len(archive)))
            archive.append(specs)
        if score<best:
            probe.run(pr,kind,specs);best=score
            (w/"best_spec.txt").write_text(repr(specs))
    return score
def option(ti):
    latest=late[ti]; earliest=pre[ti]-31
    cut=rng.choice([latest,rng.randint(earliest,latest),max(earliest,latest-rng.randrange(1,25))])
    earlier=rng.choice([cut,max(earliest,cut-rng.randrange(1,min(35,cut-earliest+1)))]) if cut>earliest else cut
    mask=rng.choice([0,1,2,4,3,5,6,7,7,7])
    return (cut,earlier,mask,rng.choice([0,63,rng.randrange(64)]),rng.choice(list(permutations((0,1,2)))),rng.choice([0,0,0,rng.randrange(64)]))
for selection in range(1,8):
    for mask,sm,ordering,shift in product(range(8),(0,63),permutations((0,1,2)),(0,8,20)):
        specs=tuple((max(pre[i]-31,late[i]-shift),max(pre[i]-31,late[i]-shift),mask,sm,ordering,0) if selection>>i&1 else None for i in range(3))
        check(specs,'grid')
        if best<=10 or time.monotonic()>stop:break
    if best<=10 or time.monotonic()>stop:break
print("grid",best,dict(tested),"elapsed",time.monotonic()-start,flush=True)
while best>10 and time.monotonic()<stop:
    specs=list(rng.choice(archive)) if rng.randrange(4) else [None]*3
    for t in rng.sample(range(3),rng.choice([1,1,2,3])):specs[t]=option(t)
    check(tuple(specs),'search')
print("done",best,dict(tested),"unique",len(created),"retained",len(archive),"sec",time.monotonic()-start,flush=True)
