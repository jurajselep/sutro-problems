"""Factor definitionally identical arithmetic obligations and check each using only its certificate."""
from collections import defaultdict
from pathlib import Path
import json,re,shutil
work=Path(__file__).resolve().parent
attempts=work.parents[1]
base=next(attempts.glob('attempt_0627*'))/'candidate/lean/Matmul4x4/Proofs'
old=next(attempts.glob('attempt_0604*'))/'candidate/lean/Matmul4x4/Proofs'
out=work.parent/'candidate/lean/Matmul4x4/Proofs'
shared=(base/'IntegerCuts.lean').read_text()
extra='''open Lean.Elab.Tactic in
elab "closeCut " h:ident : tactic => withMainContext do
  let proof ← getFVarId h
  liftMetaFinishingTactic fun goal =>
    Lean.Elab.Tactic.Omega.omega [mkFVar proof] goal
'''
shared=shared.replace('macro "cutSum ',extra+'\nmacro "cutSum ').replace('omega -splitDisjunctions))','closeCut certificate))')
(out/'IntegerCuts.lean').write_text(shared)
uses=defaultdict(list);files={}; ident=r'[a-zA-Z_]\w*'
for path in sorted(old.glob('*FamilyCase*.lean')):
    original=path.read_text().splitlines()
    compact=(base/path.name).read_text().splitlines()
    locations=iter(i for i,line in enumerate(compact) if re.search(r'\bcutSum ',line))
    files[path.name]=compact
    context={}
    branches={}
    for ix,line in enumerate(original):
        if line.startswith('theorem '):context={};branches={}
        for key,expr in re.findall(r'\((\w+) : 0 ≤ ([^\)]+)\)',line): context[key]=expr
        split=re.search(r'by_cases split : (\w+) ≤ (-?\d+)',line)
        if split:
            branch=re.search(r'· have (branch\d+)',original[ix+1])[1]
            branches[branch]=split.groups()
        branch=re.search(r'· have (branch\d+) : 0 ≤ (.+?) := by',line)
        if branch:
            x,n=branches[branch[1]]
            context[branch[1]]=f'-{x}+({n})' if branch[2].startswith('-') else f'{x}-(({n})+1)'
        if 'have neg :=' not in line: continue
        row=next(locations); src=compact[row].split('cutSum ')[1]
        cut=[]
        for term in src.split(', '):
            m=re.fullmatch(r'\(weight (\d+) (\w+)\)',term)
            w,name=(int(m[1]),m[2]) if m else (1,term)
            cut.append((context[name],w,name))
        cut.sort()
        key=tuple((expr,w) for expr,w,name in cut)
        uses[key].append((path.name,row,[name for expr,w,name in cut]))
    assert next(locations,None) is None
buckets=[[] for _ in range(6)];imports=defaultdict(set);reuse=0;count=0
for key,sites in sorted(uses.items(),key=lambda item:(-len(item[1]),item[0])):
    if len(sites)<2: continue
    name=f'cut{count}'
    variables=sorted(set(t for expr,_ in key for t in re.findall(ident,expr)))
    binders=' '.join(f'(h{i} : 0 ≤ {expr})' for i,(expr,_) in enumerate(key))
    weights=', '.join(f'(weight {w} h{i})' if w!=1 else f'h{i}' for i,(_,w) in enumerate(key))
    theorem=f'theorem {name} {{{" ".join(variables)} : Int}}\n    {binders} : False := by\n  cutSum {weights}\n'
    replacement_size=sum(len('exact '+name+' '+' '.join(args)) for _,_,args in sites)
    old_size=sum(len(files[f][r].split('cutSum ')[1])+7 for f,r,_ in sites)
    if len(theorem)+replacement_size>old_size:continue
    bucket=count%len(buckets);buckets[bucket].append(theorem)
    for f,r,args in sites:
        line=files[f][r].split('cutSum ')[0]
        files[f][r]=line+'exact '+name+' '+' '.join(args)
        imports[f].add(bucket)
    reuse+=len(sites);count+=1
for i,thms in enumerate(buckets):
    mod=f'IntegerCutGroup{i}.lean'
    (out/mod).write_text('import Matmul4x4.Proofs.IntegerCuts\nnamespace Matmul4x4.Proofs.IntegerCuts\n'+'\n'.join(thms)+'end Matmul4x4.Proofs.IntegerCuts\n')
for f,lines in files.items():
    headers=[f'import Matmul4x4.Proofs.IntegerCutGroup{i}' for i in sorted(imports[f])]
    (out/f).write_text('\n'.join(headers+lines)+'\n')
for path in [out/'IntegerCuts.lean',*out.glob('IntegerCutGroup*.lean'),*out.glob('*FamilyCase*.lean')]:
    shutil.copy2(path,work/'lean/Matmul4x4/Proofs'/path.name)
summary=dict(distinct_syntactic_cuts=len(uses),shared_lemmas=count,factored_use_sites=reuse)
(work/'summary.json').write_text(json.dumps(summary)+'\n'); print(summary)
