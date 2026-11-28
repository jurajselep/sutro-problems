from itertools import product
from pathlib import Path
from linear_cert import base, remaining, creation, surplus, tree, variables

path=Path("candidate/lean/Matmul4x4/Proofs/SparseComponentCounts.lean")
header=path.read_text().split(' := by\n')[0]
header=header.replace('maxHeartbeats 4000000','maxHeartbeats 16000000')
mapping={'n0':'n₀','n1':'n₁','n4':'n₄','q1':'q₁'}
def name(s):
    return mapping.get(s,s)

def code(node, indent):
    if node[0]=='branch':
        _,v,k,lo,hi,l,r=node
        return [f'{indent}by_cases {lo} : {name(v)} ≤ {k}',
                f'{indent}· exact (by',
                *code(l,indent+'    '),f'{indent}  )',
                f'{indent}· have {hi} : {k+1} ≤ {name(v)} := by omega',
                *code(r,indent+'  ')]
    terms=[]
    for h,k in node[1]:
        evidence=f'(Nat.zero_le {name(h)})' if h in variables else h
        terms.append(f'(Nat.mul_le_mul_left {k} {evidence})')
    while len(terms)>1:
        terms=[f'(Nat.add_le_add {terms[i]} {terms[i+1]})' if i+1<len(terms)
               else terms[i] for i in range(0,len(terms),2)]
    return [f'{indent}have contradiction := {terms[0]}',f'{indent}omega -splitDisjunctions']

out=[header+' := by',
     '  have hdepth : q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q := by omega',
     '  rcases hdepth with eq | eq | eq | hq0']
for a in range(4):
    out.append('  · ' + (f'have hq0 : q ≤ {a} := eq.le' if a<3 else 'skip'))
    if a<3:
        out += ([f'    have hq1 : {a} ≤ q := eq.ge'] if a else [])
        out += ['    have hmass := finals (by omega)', '    rw [eq] at hmass',
                '    change '+str([43,42,39][a])+' ≤ n₄+m at hmass']
    out += ['    rcases creation with hcreation | hcreation <;>',
            '      rcases surplus with ⟨hthreshold,hprod⟩ | hsurplus']
    for b,f in product(range(2), repeat=2):
        lines=code(tree(base|remaining[a]|creation[b]|surplus[f]),'      ')
        out += ['    · '+lines[0].strip(),*lines[1:]]
out += ['', 'end Matmul4x4.Proofs.SparseComponentCounts']
path.write_text('\n'.join(out)+'\n')
