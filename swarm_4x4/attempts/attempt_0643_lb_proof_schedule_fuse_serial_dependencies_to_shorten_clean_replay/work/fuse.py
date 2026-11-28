"""Combine serial Lean compilation units while preserving imports and local option scopes."""
from pathlib import Path
from functools import lru_cache
from collections import defaultdict
import json,re,sys,shutil
w=Path(__file__).resolve().parent
src=next(w.parents[1].glob('attempt_0635*'))/'candidate/lean'
out=w.parent/'candidate/lean'
entry='Matmul4x4.LowerBound'
def path(name):return Path(*name.split('.')).with_suffix('.lean')
data={};dag={};external={}
def visit(name):
    f=src/path(name)
    if name in dag or not f.is_file():return
    text=f.read_text();data[name]=text
    raw=re.findall(r'^import\s+([\w.]+)\s*$',text,re.M)
    dag[name]=[];external[name]=[]
    for dep in raw:
        if (src/path(dep)).is_file():dag[name].append(dep);visit(dep)
        else:external[name].append(dep)
visit(entry)
@lru_cache(None)
def closure(n):return {v for d in dag[n] for v in [d,*closure(d)]}
reduced={n:[d for d in deps if not any(d in closure(k) for k in deps if k!=d)] for n,deps in dag.items()}
group={n:[n] for n in dag};owner={n:n for n in dag}
# Do not serialize independent inputs of a join. Limit the total work merged into one process.
limit=int(sys.argv[1]) if len(sys.argv)>1 else 900
blocked=set(sys.argv[2:]);linecnt={n:len(s.splitlines()) for n,s in data.items()}
while True:
    dependencies={g:{owner[d] for n in ns for d in reduced[n] if owner[d]!=g} for g,ns in group.items()}
    clients=defaultdict(set)
    for g,ds in dependencies.items():
        for dep in ds:clients[dep].add(g)
    choices=[]
    for g,ds in dependencies.items():
        for dep in ds:
            if len(clients[dep])!=1 or g==entry or g in blocked or dep in blocked:continue
            size=sum(linecnt[n] for n in group[g]+group[dep])
            # Small, isolated prerequisites can be fused at a join without collapsing both heavy branches.
            if len(ds)>1 and (limit<=1400 or sum(linecnt[n] for n in group[dep])>450):continue
            if size<=limit:choices.append((size,g,dep))
    if not choices:break
    _,g,dep=min(choices);members=group.pop(dep)+group[g];group[g]=members
    for n in members:owner[n]=g
changes=0
for g,ns in group.items():
    imports=[];members=set(ns)
    for n in ns:
        for d in [*external[n],*[owner[k] for k in reduced[n] if k not in members]]:
            if d not in imports:imports.append(d)
    chunks=['\n'.join('import '+d for d in imports)]
    for n in ns:
        body=re.sub(r'^import\s+[\w.]+[ \t]*\n','',data[n],flags=re.M).strip()
        if len(ns)>1:body='section\n'+body+'\nend'
        chunks.append(body)
    if len(ns)==1 and set(dag[g])==set(reduced[g]) and all(owner[d]==d for d in dag[g]):continue
    source='\n\n'.join(chunks)+'\n'
    for n in ns:
        text=source if n==g else f'import {g}\n'
        for root in (out,w/'lean'):(root/path(n)).write_text(text)
        changes+=1
summary=dict(original_modules=len(dag),reachable_groups=len(group),contracted={g:ns for g,ns in group.items() if len(ns)>1},changed_files=changes)
(w/'groups.json').write_text(json.dumps(summary,indent=2)+'\n')
print(summary['original_modules'],summary['reachable_groups'],changes,flush=True)
