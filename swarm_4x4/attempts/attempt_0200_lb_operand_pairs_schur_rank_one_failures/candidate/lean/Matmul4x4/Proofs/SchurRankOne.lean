import Matmul4x4.Proofs.SchurThree

namespace Matmul4x4.Proofs.SchurRankOne
open Pigeonhole SchurThree
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Coordinates of an actual 4×4 binary matrix. a is its top-left entry,
u the rest of its first row, v the rest of its first column, d the lower block. -/
structure Block where
  a : Bool
  u : V
  v : V
  d : M

def gate (b : Bool) (x : V) : V := if b then x else 0
private theorem dot_gate (b : Bool) (x y : V) : dot (gate b x) y = (b && dot x y) := by
  cases b <;> simp [gate,dot_zero]
private theorem cancel (a b : Bool) : bxor (bxor a b) b = a := by cases a <;> cases b <;> rfl

/-- Row-vector multiplication by the indicated binary block matrix. -/
def applyBlock (b : Block) (x : Bool×V) : Bool×V :=
  (bxor (x.1 && b.a) (dot x.2 b.v), vx (act b.d x.2) (gate x.1 b.u))

/-- B has an inverse A and the actual top-left entry of A is one. -/
def Selected (b : Block) : Prop := ∃ invMap : Bool×V → Bool×V,
  (∀ x, invMap (applyBlock b x)=x) ∧ (∀ x, applyBlock b (invMap x)=x) ∧
  (invMap (true,0)).1 = true

def matrix (d : M) (u v : V) : Block := ⟨!(dot (act (inv d) u) v),u,v,d⟩
private def forward (d : M) (u v : V) (x : Bool×V) : Bool×V :=
  let y := vx (act d x.2) (gate x.1 u)
  (bxor x.1 (dot (act (inv d) y) v),y)
private def backward (d : M) (u v : V) (x : Bool×V) : Bool×V :=
  let b := bxor x.1 (dot (act (inv d) x.2) v)
  (b,act (inv d) (vx x.2 (gate b u)))

private theorem action (d : M) (hd : d∈gl) (u v : V) (x : Bool×V) :
    applyBlock (matrix d u v) x = forward d u v x := by
  obtain ⟨b,z⟩ := x
  cases b
  · simp [applyBlock,matrix,forward,gate,vx_zero,inverse_action d hd,false_bxor]
  · simp only [applyBlock,matrix,forward,gate,ite_true,Bool.true_and,act_add,(inverse_action d hd z).1,dot_add]
    cases dot z v <;> cases dot (act (inv d) u) v <;> rfl

/-- Both inverse identities and the selected entry follow from the Schur
factorization, for every one of the 64 input pairs at each invertible d. -/
theorem matrix_selected (d : M) (hd : d∈gl) (u v : V) : Selected (matrix d u v) := by
  refine ⟨backward d u v,?_,?_,?_⟩
  · rintro ⟨b,x⟩
    rw [action d hd]
    simp only [forward,backward,cancel,vx_cancel,(inverse_action d hd x).1]
  · rintro ⟨b,x⟩
    rw [action d hd]
    simp only [forward,backward,(inverse_action d hd _).2,vx_cancel,cancel]
  · simp [backward,act_zero,dot_zero,bxor_false]

/-- Entrywise Frobenius pairing of the general selector W with the actual B. -/
def form (w b : Block) : Bool :=
  bxor (bxor (w.a && b.a) (dot w.u b.u)) (bxor (dot w.v b.v) (inner w.d b.d))
private def offset (w : Block) (d : M) (u : V) := bxor (bxor w.a (dot w.u u)) (inner w.d d)
private def slope (w : Block) (d : M) (u : V) := vx (gate w.a (act (inv d) u)) w.v
private theorem scalar : ∀ a p r c b : Bool,
    bxor (bxor (a && !p) r) (bxor c b) = bxor (bxor (bxor a r) b) (bxor (a && p) c) := by decide
private theorem affine (w : Block) (d : M) (u v : V) :
    form w (matrix d u v) = bxor (offset w d u) (dot (slope w d u) v) := by
  simp only [form,matrix,offset,slope,dot_add,dot_gate]
  exact scalar _ _ _ _ _

def fiber (w : Block) (d : M) (u : V) := sumList (fun v => (!form w (matrix d u v)).toNat) vectors
def blockCount (w : Block) (d : M) := sumList (fiber w d) vectors
def schurCount (w : Block) := sumList (blockCount w) gl

private theorem fiber_four (w : Block) (d : M) (u : V) (h : slope w d u≠0) : fiber w d u=4 := by
  simp only [fiber,affine]
  exact balanced _ _ h

/-- W11=1 leaves at least seven nonconstant three-variable forms for each
of the 168 invertible lower blocks. -/
theorem top_one (w : Block) (top : w.a=true) : 4704≤schurCount w := by
  have per (d : M) (hd : d∈gl) : 28≤blockCount w d := by
    let e := act d w.v
    rw [←seven e]
    apply sumList_le
    intro u _
    by_cases hu : u=e
    · simp [hu]
    · have good : slope w d u ≠ 0 := by
        simp only [slope,top,gate,ite_true]
        apply vx_ne
        intro eq
        have back := congrArg (act d) eq
        rw [(inverse_action d hd u).2] at back
        exact hu back
      simp [hu,fiber_four w d u good]
  have lower := sumList_le (fun _ => 28) (blockCount w) gl per
  simpa [sumList_const,gl_length,schurCount] using lower

private theorem sum_mul {α} (k : Nat) (g : α→Nat) (xs : List α) :
    sumList (fun x => k*g x) xs=k*sumList g xs := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_add]

private theorem flat (w : Block) (top : w.a=false) (colz : w.v=0) (d : M) :
    blockCount w d = 8*sumList (fun u => (!bxor (inner w.d d) (dot w.u u)).toNat) vectors := by
  have per (u : V) : fiber w d u=8*(!bxor (inner w.d d) (dot w.u u)).toNat := by
    simp [fiber,affine,slope,top,gate,colz,vx_zero,dot_zero,bxor_false,offset,false_bxor,sumList_const]
    rw [bxor_comm,Nat.mul_comm]; rfl
  rw [blockCount,funext per,sum_mul]

/-- For a nonzero off-diagonal coefficient and W11=0, exactly half of all
10,752 Schur parameter triples are failures. -/
theorem off_diagonal (w : Block) (top : w.a=false) (nz : w.u≠0 ∨ w.v≠0) : schurCount w=5376 := by
  have per (d : M) : blockCount w d=32 := by
    by_cases colz : w.v=0
    · rw [flat w top colz, balanced w.u _ (by rcases nz with h|h; exact h; contradiction)]
    · have unit (u : V) : fiber w d u=4 := by
        apply fiber_four
        simp [slope,top,gate,vx_comm (0:V) w.v,vx_zero,colz]
      rw [blockCount,funext unit,sumList_const]; rfl
  rw [schurCount,funext per,sumList_const,gl_length]

/-- With only a lower 3×3 selector block, the exact count is 64 times the
verified number of its zero pairings on GL3. -/
theorem bottom_only (w : Block) (top : w.a=false) (rowz : w.u=0) (colz : w.v=0) :
    schurCount w=64*zeros w.d := by
  have per (d : M) : blockCount w d=64*(!inner w.d d).toNat := by
    simp only [flat w top colz,rowz,dot_zero,bxor_false,sumList_const]
    cases inner w.d d <;> rfl
  rw [schurCount,funext per,sum_mul]; rfl

theorem schur_floor (w : Block) : 4608≤schurCount w := by
  cases top : w.a with
  | true => have h := top_one w top; omega
  | false =>
    by_cases h : w.u≠0 ∨ w.v≠0
    · rw [off_diagonal w top h]; decide
    · have eq := bottom_only w top (by by_cases hz : w.u=0; exact hz; exact False.elim (h (Or.inl hz))) (by by_cases hz : w.v=0; exact hz; exact False.elim (h (Or.inr hz)))
      have floor := bottom_floor w.d
      omega

end Matmul4x4.Proofs.SchurRankOne
