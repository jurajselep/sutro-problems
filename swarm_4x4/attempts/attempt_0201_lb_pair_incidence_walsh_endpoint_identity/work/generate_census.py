"""Emit exact ordinary Lean checks for the ten one-pencil survivor classes of #193."""
from pathlib import Path
import json
W=Path(__file__).resolve().parent
S=W.parent/'candidate/lean/Matmul4x4/Proofs/WalshMaskBounds.lean'
rows=json.loads(next(W.parents[1].glob('attempt_0193*/work/summary.json')).read_text())['cosets']
def mul(a,b):
 r=0
 for _ in range(4):
  if b&1:r^=a
  b>>=1;a=(a<<1)^((a&8) and 19)
 return r
def moved(h,a,j):
 out=0
 for f in range(1,16):
  if (h>>f)&1:
   g=f
   for _ in range(j):g=mul(g,g)
   out|=1<<mul(a,g)
 return out
txt='''import Matmul4x4.Proofs.WalshEnvelope

namespace Matmul4x4.Proofs.WalshMaskBounds
open Pigeonhole EndpointStarBudget WalshEnvelope

set_option maxRecDepth 16384
set_option maxHeartbeats 16000000

private def xt (a : Nat) := (2*a) ^^^ (if a.testBit 3 then 19 else 0)
private def mul (a b : Nat) :=
  (if b.testBit 0 then a else 0) ^^^ (if b.testBit 1 then xt a else 0) ^^^
  (if b.testBit 2 then xt (xt a) else 0) ^^^ (if b.testBit 3 then xt (xt (xt a)) else 0)
private def squaring : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => squaring n (mul x x)

/-- The semilinear change of four-bit character coordinates f ↦ a f^(2^j)
in the companion basis with modulus x⁴+x+1; one such change moves an entire high mask. -/
def moved (h : Nat) (a : F) (j : Fin 4) := sumList
  (fun f : F => if high h f then 2^(mul a.val (squaring j.val f.val)) else 0) (finList 16)
'''
for v in rows:
 h=v['H'];l=v['L'];q=2 if v['p']==40 else 0
 bound=v['per_coset_upper']
 orbit=sorted({moved(h,a,j) for a in range(1,16) for j in range(4)})
 chunks=[orbit[i:i+6] for i in range(0,len(orbit),6)]
 def pred(x):return f'ceiling {x} {q} {l} 2≤{bound}'+(f' ∧ eligibleLimit {x} 0≤21' if h==624 else '')
 for ix,c in enumerate(chunks):
  txt+=f'''\nprivate def part{h}_{ix} : List Nat := {c}
private theorem checked{h}_{ix} : part{h}_{ix}.all (fun h => decide ({pred("h")})) = true := by decide
'''
 txt+=f'''\nprivate def orbit{h} := '''+' ++ '.join(f'part{h}_{i}' for i in range(len(chunks)))+f'''
private theorem covers{h} : ∀ (a : F) (j : Fin 4), 0<a.val → moved {h} a j∈orbit{h} := by decide
theorem bound{h} (a : F) (j : Fin 4) (ha : 0<a.val) :
    {pred("(moved "+str(h)+" a j)")} := by
  have allv : orbit{h}.all (fun h => decide ({pred("h")}))=true := by
    simp only [orbit{h}, List.all_append, '''+', '.join(f'checked{h}_{i}' for i in range(len(chunks)))+''', Bool.true_and]
  exact of_decide_eq_true (List.all_eq_true.mp allv _ (covers'''+str(h)+''' a j ha))
'''
txt+='\nend Matmul4x4.Proofs.WalshMaskBounds\n'
S.write_text(txt)
