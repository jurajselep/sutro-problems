"""Slice top-level theorem commands by kernel reachability and retained source references."""
from collections import defaultdict
from pathlib import Path
import json,re,sys
work=Path(__file__).resolve().parent
source=next(work.parents[1].glob('attempt_0627*'))/'candidate/lean'
out=work.parent/'candidate/lean'
ranges=defaultdict(list)
for line in (work/'declarations.tsv').read_text().splitlines():
    mod,name,a,b,live=line.split('\t')
    if mod.startswith('Matmul4x4.Proofs.'):
        ranges[mod].append((int(a)-1,int(b),name,live=='true'))
files={}; dead={}; tokens=re.compile(r"[\w']+")
declaration=re.compile(r"^(?:(?:private|protected|noncomputable)\s+)*(?:theorem|lemma)\s+([\w.']+)")
for mod,rows in ranges.items():
    path=Path(*mod.split('.')).with_suffix('.lean')
    if not (source/path).exists():continue
    lines=(source/path).read_text().splitlines(keepends=True);files[path]=lines
    kept=[(a,b) for a,b,_,live in rows if live]
    for a,b,name,live in rows:
        if live or a>=len(lines):continue
        match=declaration.match(lines[a])
        if not match or match[1].split('.')[-1]!=name.split('.')[-1]:continue
        if any(x<b and y>a for x,y in kept):continue
        dead[path,a]=(b,match[1].split('.')[-1])
def clean_comment(line):
    return line.partition('--')[0]
def excluded_blocks():
    excluded=defaultdict(set)
    for (p,a),(b,_) in dead.items():
        excluded[p].update(range(a,b))
    return excluded
total=len(dead)
# Guard elaboration-time references such as rewrite tactics and simp lists.
while True:
    excluded=excluded_blocks();mentioned=set()
    for p,lines in files.items():
        for i,line in enumerate(lines):
            if i in excluded[p] or line.lstrip().startswith(('#print axioms','--','/--','/-','*')):continue
            mentioned.update(tokens.findall(clean_comment(line)))
    restore=[k for k,(_,n) in dead.items() if n in mentioned]
    if not restore:break
    for k in restore:del dead[k]
excluded=excluded_blocks();byfile={}
for path,indices in excluded.items():
    if not indices:continue
    lines=files[path]; names={v[1] for k,v in dead.items() if k[0]==path}
    for i,line in enumerate(lines):
        if line.lstrip().startswith('#print axioms') and set(tokens.findall(line))&names:indices.add(i)
    # Strip documentation attached directly to each removed declaration.
    for (p,a),(_,_) in dead.items():
        if p!=path:continue
        j=a-1
        if j>=0 and lines[j].rstrip().endswith('-/'):
            while j>=0 and '/-' not in lines[j]:j-=1
            if j>=0 and lines[j].lstrip().startswith('/--'):indices.update(range(j,a))
    text=''.join(s for i,s in enumerate(lines) if i not in indices)
    for directory in (out,work/'lean'):(directory/path).write_text(text)
    byfile[path.name]=len(indices)
result=dict(unreachable_theorem_commands=total,removed_commands=len(dead),files=len(byfile),lines_removed_by_file=byfile)
(work/'slice.json').write_text(json.dumps(result,indent=2)+'\n')
print(total,len(dead),len(byfile),sum(byfile.values()))
