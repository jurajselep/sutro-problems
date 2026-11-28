"""Create the explicit small GF(2) matrix and parity data checked in SchurThree.lean."""
from pathlib import Path
import json
base=Path(__file__).resolve().parent.parent
rows=lambda d: tuple((d>>(3*i))&7 for i in range(3))
def act(d,x):
    v=0
    for i,y in enumerate(rows(d)):
        if x>>i&1:v^=y
    return v
GL=[]; inv=[0]*512
for d in range(512):
    ys=[act(d,u) for u in range(8)]
    if len(set(ys))!=8:continue
    GL.append(d); inv[d]=sum(ys.index(1<<i)<<(3*i) for i in range(3))
assert len(GL)==168
counts=[sum((r&d).bit_count()%2==0 for d in GL) for r in range(512)]
from collections import Counter
(base/'work/three.json').write_text(json.dumps(dict(gl=len(GL),zero_counts=sorted(Counter(counts).items()),minimum=min(counts)),indent=2)+'\n')
parity=sum(1<<i for i in range(512) if i.bit_count()%2)
def literal(xs):return ',\n  '.join(','.join(map(str,xs[i:i+16])) for i in range(0,len(xs),16))
head='''import Matmul4x4.Proofs.Pigeonhole

namespace Matmul4x4.Proofs.SchurThree
open Pigeonhole
abbrev V := Fin 8
abbrev M := Fin 512
set_option maxHeartbeats 200000000
set_option maxRecDepth 16384

def vectors : List V := [0,1,2,3,4,5,6,7]
def gl : List M := [\n  '''+literal(GL)+''']
private def inverseTable : Array M := #[\n  '''+literal(inv)+''']
def inv (d : M) : M := inverseTable[d.val]?.getD 0
private def parityWord := '''+str(parity)+'''
def parity (n : Nat) : Bool := parityWord.testBit n

def vx (x y : V) : V := Fin.ofNat 8 (x.val ^^^ y.val)
def dot (x y : V) : Bool := parity (x.val &&& y.val)
def inner (r d : M) : Bool := parity (r.val &&& d.val)

/-- A 3×3 matrix is its three rows in row-major least-significant-bit order. -/
def act (d : M) (x : V) : V :=
  Fin.ofNat 8 ((if x.val.testBit 0 then d.val%8 else 0) ^^^
    (if x.val.testBit 1 then (d.val/8)%8 else 0) ^^^
    (if x.val.testBit 2 then d.val/64 else 0))

/-- Certify the compressed parity word against the componentwise GF(2) sum. -/
theorem parity_spec : ∀ x : M, parity x.val =
  bxor (bxor (bxor (bxor (bxor (bxor (bxor (bxor (x.val.testBit 0) (x.val.testBit 1))
    (x.val.testBit 2)) (x.val.testBit 3)) (x.val.testBit 4)) (x.val.testBit 5))
    (x.val.testBit 6)) (x.val.testBit 7)) (x.val.testBit 8) := by decide +kernel

theorem gl_length : gl.length=168 := by decide
theorem gl_sublist : gl.Sublist (List.finRange 512) := by decide +kernel
theorem gl_nodup : gl.Nodup := by decide +kernel

theorem vx_comm : ∀ x y : V, vx x y = vx y x := by decide
theorem vx_cancel : ∀ x y : V, vx (vx x y) y=x := by decide
theorem vx_zero : ∀ x : V, vx x 0=x := by decide
theorem vx_ne : ∀ x y : V, x ≠ y → vx x y ≠ 0 := by decide
theorem dot_zero : ∀ x : V, dot 0 x=false := by decide
theorem dot_right_zero : ∀ x : V, dot x 0=false := by decide
theorem dot_add : ∀ x y z : V, dot (vx x y) z = bxor (dot x z) (dot y z) := by decide
theorem act_add : ∀ (d : M) (x y : V), act d (vx x y) = vx (act d x) (act d y) := by decide +kernel
theorem act_zero : ∀ d : M, act d 0=0 := by decide +kernel

private theorem inverse_checks : gl.all (fun d => vectors.all (fun x =>
    act (inv d) (act d x) == x && act d (act (inv d) x) == x)) = true := by decide +kernel

theorem inverse_action (d : M) (hd : d∈gl) (x : V) :
    act (inv d) (act d x)=x ∧ act d (act (inv d) x)=x := by
  have hv : ∀ z : V, z∈vectors := by decide
  have check := List.all_eq_true.mp (List.all_eq_true.mp inverse_checks d hd) x (hv x)
  simpa only [Bool.and_eq_true,beq_iff_eq] using check

/-- The number of zeros of any nonconstant affine form in three variables. -/
theorem balanced : ∀ (k : V) (b : Bool), k≠0 →
  sumList (fun v => (!bxor b (dot k v)).toNat) vectors=4 := by decide +kernel

theorem seven : ∀ e : V, sumList (fun u => if u=e then 0 else 4) vectors=28 := by decide

/-- Independently enumerate the 512 bottom-block functionals on the 168
invertible three-by-three binary matrices. -/
def zeros (r : M) := sumList (fun d => (!inner r d).toNat) gl
'''
for i in range(8):head+=f'private theorem page{i} : ∀ j : Fin 64, 72 ≤ zeros (Fin.ofNat 512 ({i}*64+j.val)) := by decide +kernel\n'
head+='''
theorem bottom_floor (r : M) : 72≤zeros r := by
  let j : Fin 64 := ⟨r.val%64, by omega⟩
  have k : r.val/64 < 8 := by have := r.isLt; omega
  have disj : r.val/64=0 ∨ r.val/64=1 ∨ r.val/64=2 ∨ r.val/64=3 ∨ r.val/64=4 ∨ r.val/64=5 ∨ r.val/64=6 ∨ r.val/64=7 := by omega
  rcases disj with k|k|k|k|k|k|k|k
'''
for i in range(8):head+=f'  · have eq : r=Fin.ofNat 512 ({i}*64+j.val) := by apply Fin.ext; simp only [Fin.val_ofNat]; dsimp [j]; have := r.isLt; omega\n    exact eq ▸ page{i} j\n'
head+='\nend Matmul4x4.Proofs.SchurThree\n';(base/'candidate/lean/Matmul4x4/Proofs/SchurThree.lean').write_text(head)
