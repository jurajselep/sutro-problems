"""Replace repeated arithmetic proofs with a shared branching lemma and cut syntax."""
import re
import shutil
from pathlib import Path
work = Path(__file__).resolve().parent
base = next(work.parents[1].glob('attempt_0604*')) / 'candidate/lean/Matmul4x4/Proofs'
out = work.parent/'candidate/lean/Matmul4x4/Proofs'
common = '''import Lean
namespace Matmul4x4.Proofs.IntegerCuts
theorem splitInteger (x b : Int)
    (left : 0 ≤ -x+b → False) (right : 0 ≤ x-(b+1) → False) : False := by
  by_cases h : x ≤ b
  · exact left (by omega)
  · exact right (by omega)

theorem weight (n : Nat) {x : Int} (h : 0 ≤ x) : 0 ≤ (n : Int)*x :=
  Int.mul_nonneg (Int.natCast_nonneg _) h

open Lean
private partial def sumProofs (terms : Array (TSyntax `term)) : MacroM (TSyntax `term) := do
  if terms.size = 1 then return terms[0]!
  let mid := terms.size / 2
  let left ← sumProofs (terms.extract 0 mid)
  let right ← sumProofs (terms.extract mid terms.size)
  `(Int.add_nonneg $left $right)

macro "cutSum " hs:term,+ : tactic => do
  let certificate ← sumProofs hs.getElems
  `(tactic| (have certificate := $certificate; omega -splitDisjunctions))
'''
common+='end Matmul4x4.Proofs.IntegerCuts\n'
(out/'IntegerCuts.lean').write_text(common)
counts={'cuts':0,'splits':0,'families':0}
for path in sorted(base.glob('*FamilyCase*.lean')):
    lines=path.read_text().splitlines()
    dest=["import Matmul4x4.Proofs.IntegerCuts"]
    i=0
    bullet=None
    while i<len(lines):
        line=lines[i]; stripped=line.strip(); spaces=len(line)-len(line.lstrip()); replacement=stripped
        if stripped.startswith('by_cases split : '):
            x,b=stripped.removeprefix('by_cases split : ').split(' ≤ ')
            branch=re.search(r'· have (\w+)',lines[i+1])[1]
            replacement=f'apply splitInteger {x} ({b}) <;> intro {branch}'
            counts['splits']+=1
        elif stripped.startswith('· have branch'):
            bullet=spaces; i+=1; continue
        elif stripped.startswith('have neg := '):
            expr=stripped.split(' := ',1)[1].replace('Int.add_nonneg','')
            expr=re.sub(r'\(Int.mul_nonneg \(show \(0:Int\) ≤ (\d+) by decide\) (\w+)\)',r'W\1_\2',expr)
            terms=re.findall(r'\w+',expr)
            assert not any(t in ['show','decide','Int','mul_nonneg'] for t in terms)
            terms=[re.sub(r'^W(\d+)_(\w+)$',r'(weight \1 \2)',t) for t in terms]
            replacement='cutSum '+', '.join(terms)
            i+=1; assert lines[i].strip()=='omega -splitDisjunctions'
            counts['cuts']+=1
        elif stripped=='apply excluded':
            j=i+1
            while not lines[j].strip().startswith('exact ⟨'): j+=1
            idx=sum(l.strip()=='apply Or.inr' for l in lines[i:j])
            witness='⟨by clear excluded; omega, by clear excluded; omega, by clear excluded; omega⟩'
            if any(l.strip()=='apply Or.inl' for l in lines[i:j]):
                witness=f'(Or.inl {witness})'
            for _ in range(idx): witness=f'(Or.inr {witness})'
            replacement=f'exact excluded {witness}'
            i=j; counts['families']+=1
        elif stripped.startswith('namespace '):
            replacement=stripped+'\nopen Matmul4x4.Proofs.IntegerCuts'
        if bullet is not None:
            assert spaces==bullet+2
            dest.append(' '*bullet+'· '+replacement); bullet=None
        else:
            dest.append(' '*spaces+replacement)
        i+=1
    (out/path.name).write_text('\n'.join(dest)+'\n')
for f in [out/'IntegerCuts.lean', *out.glob('*FamilyCase*.lean')]:
    shutil.copy2(f, work/'lean/Matmul4x4/Proofs'/f.name)
print(counts)
