"""Encode the original rows with coefficient bit masks for Lean kernel reduction."""
from exact import *
from collections import defaultdict
d=work/'lean/Matmul4x4/Proofs'
def expression(items):
    grouped=defaultdict(int)
    for j,val in items:
        if val:grouped[val]|=1<<j
    s='0'
    for v,bits in sorted(grouped.items()):
        s=f'if ({bits}:Nat).testBit j then ({v}:Int) else '+s
    return s
def write(y,ss):
    case=y['case'];rows,box,roles=data(case,ss);cut=y['proof']['cut']
    name='EndpointBox'+str(case[3])+'x'+str(case[4])
    vals=[]
    for i,w in cut:
        lo,hi,terms=rows[i];lower=lo if w>0 else -hi
        exp=expression((j,v*(1 if w>0 else -1)) for j,v in terms.items())
        vals.append(f'  ⟨⟨{lower},fun j => {exp}⟩,{abs(w)}⟩')
    a=expression((j,minv) for j,(minv,maxv) in enumerate(box));b=expression((j,maxv) for j,(minv,maxv) in enumerate(box))
    src=f'''import Matmul4x4.Proofs.EndpointLinearReplay
namespace Matmul4x4.Proofs.{name}
open EndpointLinearReplay
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000

def boxes : List Box := (List.range {len(box)}).map (fun j => ⟨j,{a},{b}⟩)
def inequalities : List Weighted := [
'''+',\n'.join(vals)+''']

private theorem cut : total boxes (ceiling inequalities)<target inequalities := by decide +kernel

theorem impossible (x : Nat → Int) (bounds : ∀ b∈boxes,b.lo≤x b.key ∧ x b.key≤b.hi)
    (physical : ∀ r∈inequalities,r.row.lower ≤ total boxes (fun b => r.row.coeff b.key*x b.key)) : False :=
  exclude inequalities boxes cut x bounds physical

#print axioms impossible
end Matmul4x4.Proofs.'''+name+'\n'
    (d/(name+'.lean')).write_text(src);return name
if __name__=='__main__':
    spectra={str(c):s[0] for c,s in map(json.loads,(prior/'near-survive.jsonl').read_text().splitlines())}
    stack=sorted(map(json.loads,(work/'proofs-root.jsonl').read_text().splitlines()),key=lambda y:len(y['proof']['cut']))
    names=[write(y,spectra[str(y['case'])]) for y in stack]
    (work/'boxmodules.txt').write_text('\n'.join(names)+'\n')
