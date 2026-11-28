import Matmul4x4.Proofs.Pigeonhole

namespace Matmul4x4.Proofs.SchurThree
open Pigeonhole
abbrev V := Fin 8
abbrev M := Fin 512
set_option maxHeartbeats 200000000
set_option maxRecDepth 16384

def vectors : List V := [0,1,2,3,4,5,6,7]
def gl : List M := [
  84,85,86,87,92,93,94,95,98,99,102,103,106,107,110,111,
  114,115,116,117,122,123,124,125,140,141,142,143,156,157,158,159,
  161,163,165,167,169,171,172,174,177,179,181,183,185,187,188,190,
  204,205,206,207,212,213,214,215,225,226,229,230,233,234,236,239,
  241,242,244,247,249,250,253,254,266,267,270,271,273,275,277,279,
  281,282,285,286,298,299,302,303,305,307,309,311,313,314,317,318,
  330,331,334,335,337,339,340,342,345,346,348,351,354,355,358,359,
  369,370,372,375,377,379,380,382,394,395,396,397,401,403,405,407,
  409,410,412,415,417,419,421,423,425,426,428,431,442,443,444,445,
  458,459,460,461,465,467,468,470,473,474,477,478,481,482,485,486,
  489,491,492,494,498,499,500,501]
private def inverseTable : Array M := #[
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,84,340,212,468,0,0,0,0,116,372,500,244,
  0,0,140,172,0,0,156,188,0,0,396,428,0,0,444,412,
  0,0,204,492,92,380,0,0,0,0,460,236,124,348,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,98,226,354,482,
  0,0,0,0,0,0,0,0,0,0,0,0,102,486,358,230,
  0,161,0,165,0,163,0,167,0,225,0,485,99,0,359,0,
  0,417,0,421,0,423,0,419,0,481,0,229,103,0,355,0,
  0,0,0,0,0,0,0,0,0,0,0,0,114,242,498,370,
  0,0,0,0,86,470,214,342,0,0,0,0,0,0,0,0,
  0,169,141,0,0,187,159,0,0,233,461,0,123,0,0,351,
  0,489,205,0,95,0,0,379,0,425,397,0,0,415,443,0,
  0,0,0,0,0,0,0,0,0,0,266,282,0,0,298,314,
  0,273,0,275,0,277,0,279,0,281,267,0,0,317,303,0,
  0,0,0,0,0,0,0,0,0,0,270,318,0,0,302,286,
  0,305,0,311,0,309,0,307,0,313,271,0,0,285,299,0,
  0,0,0,0,0,0,0,0,0,0,394,410,0,0,442,426,
  0,337,0,467,85,0,215,0,0,345,459,0,125,0,0,239,
  0,0,142,190,0,0,158,174,0,0,0,0,0,0,0,0,
  0,377,207,0,93,0,0,491,0,369,0,247,117,0,499,0,
  0,0,0,0,0,0,0,0,0,0,330,474,106,250,0,0,
  0,401,0,403,0,407,0,405,0,473,331,0,111,0,0,253,
  0,177,0,183,0,179,0,181,0,249,335,0,107,0,0,477,
  0,0,0,0,0,0,0,0,0,0,334,254,110,478,0,0,
  0,0,0,0,0,0,0,0,0,0,458,346,122,234,0,0,
  0,465,0,339,87,0,213,0,0,409,395,0,0,431,445,0,
  0,185,143,0,0,171,157,0,0,241,0,375,115,0,501,0,
  0,0,206,382,94,494,0,0,0,0,0,0,0,0,0,0]
def inv (d : M) : M := inverseTable[d.val]?.getD 0
private def parityWord := 7877703466965951741784356862959128443265788382021580589009765834561689170293574700951863729220303088751879007905492507289381878411509378061636115163081110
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
private theorem page0 : ∀ j : Fin 64, 72 ≤ zeros (Fin.ofNat 512 (0*64+j.val)) := by decide +kernel
private theorem page1 : ∀ j : Fin 64, 72 ≤ zeros (Fin.ofNat 512 (1*64+j.val)) := by decide +kernel
private theorem page2 : ∀ j : Fin 64, 72 ≤ zeros (Fin.ofNat 512 (2*64+j.val)) := by decide +kernel
private theorem page3 : ∀ j : Fin 64, 72 ≤ zeros (Fin.ofNat 512 (3*64+j.val)) := by decide +kernel
private theorem page4 : ∀ j : Fin 64, 72 ≤ zeros (Fin.ofNat 512 (4*64+j.val)) := by decide +kernel
private theorem page5 : ∀ j : Fin 64, 72 ≤ zeros (Fin.ofNat 512 (5*64+j.val)) := by decide +kernel
private theorem page6 : ∀ j : Fin 64, 72 ≤ zeros (Fin.ofNat 512 (6*64+j.val)) := by decide +kernel
private theorem page7 : ∀ j : Fin 64, 72 ≤ zeros (Fin.ofNat 512 (7*64+j.val)) := by decide +kernel

theorem bottom_floor (r : M) : 72≤zeros r := by
  let j : Fin 64 := ⟨r.val%64, by omega⟩
  have k : r.val/64 < 8 := by have := r.isLt; omega
  have disj : r.val/64=0 ∨ r.val/64=1 ∨ r.val/64=2 ∨ r.val/64=3 ∨ r.val/64=4 ∨ r.val/64=5 ∨ r.val/64=6 ∨ r.val/64=7 := by omega
  rcases disj with k|k|k|k|k|k|k|k
  · have eq : r=Fin.ofNat 512 (0*64+j.val) := by apply Fin.ext; simp only [Fin.val_ofNat]; dsimp [j]; have := r.isLt; omega
    exact eq ▸ page0 j
  · have eq : r=Fin.ofNat 512 (1*64+j.val) := by apply Fin.ext; simp only [Fin.val_ofNat]; dsimp [j]; have := r.isLt; omega
    exact eq ▸ page1 j
  · have eq : r=Fin.ofNat 512 (2*64+j.val) := by apply Fin.ext; simp only [Fin.val_ofNat]; dsimp [j]; have := r.isLt; omega
    exact eq ▸ page2 j
  · have eq : r=Fin.ofNat 512 (3*64+j.val) := by apply Fin.ext; simp only [Fin.val_ofNat]; dsimp [j]; have := r.isLt; omega
    exact eq ▸ page3 j
  · have eq : r=Fin.ofNat 512 (4*64+j.val) := by apply Fin.ext; simp only [Fin.val_ofNat]; dsimp [j]; have := r.isLt; omega
    exact eq ▸ page4 j
  · have eq : r=Fin.ofNat 512 (5*64+j.val) := by apply Fin.ext; simp only [Fin.val_ofNat]; dsimp [j]; have := r.isLt; omega
    exact eq ▸ page5 j
  · have eq : r=Fin.ofNat 512 (6*64+j.val) := by apply Fin.ext; simp only [Fin.val_ofNat]; dsimp [j]; have := r.isLt; omega
    exact eq ▸ page6 j
  · have eq : r=Fin.ofNat 512 (7*64+j.val) := by apply Fin.ext; simp only [Fin.val_ofNat]; dsimp [j]; have := r.isLt; omega
    exact eq ▸ page7 j

end Matmul4x4.Proofs.SchurThree
