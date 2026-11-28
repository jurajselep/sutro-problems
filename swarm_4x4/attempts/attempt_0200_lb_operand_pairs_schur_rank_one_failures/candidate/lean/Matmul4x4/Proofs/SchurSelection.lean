import Matmul4x4.Proofs.SchurRankOne

namespace Matmul4x4.Proofs.SchurSelection
open Pigeonhole SchurThree SchurRankOne
set_option maxRecDepth 8192
set_option maxHeartbeats 30000000

private theorem kernel_test : ∀ d : M, (∀ x : V, act d x=0 → x=0) → d∈gl := by decide +kernel
private theorem gl_filter : (List.finRange 512).filter (fun d : M => decide (d∈gl)) = gl := by decide +kernel
private theorem vx_self : ∀ x : V, vx x x=0 := by decide
private theorem coeff_true (a b : Bool) (h : bxor a b=true) : a= !b := by cases a <;> cases b <;> trivial

/-- The Schur parameterization covers exactly the invertible B with inverse
entry A11=1. Injectivity of B forces D to be invertible, including when B's
lower row applied to a kernel vector would otherwise equal the first basis row. -/
theorem selection_iff (b : Block) :
    Selected b ↔ b.d∈gl ∧ b.a=(matrix b.d b.u b.v).a := by
  constructor
  · rintro ⟨back,left,_,sel⟩
    have inj (x y : Bool×V) (h : applyBlock b x=applyBlock b y) : x=y :=
      (left x).symm.trans ((congrArg back h).trans (left y))
    have zero : applyBlock b (false,0)=(false,0) := by
      simp [applyBlock,SchurRankOne.gate,act_zero,dot_zero,false_bxor,vx_zero]
    have hd : b.d∈gl := kernel_test b.d (by
      intro x null
      cases tag : dot x b.v with
      | false =>
        have same : applyBlock b (false,x)=applyBlock b (false,0) := by
          rw [zero]; simp [applyBlock,SchurRankOne.gate,null,tag,vx_zero,false_bxor]
        exact congrArg Prod.snd (inj _ _ same)
      | true =>
        have hit : applyBlock b (false,x)=(true,0) := by
          simp [applyBlock,SchurRankOne.gate,null,tag,vx_zero,false_bxor]
        have left' := left (false,x)
        rw [hit] at left'
        have bad := congrArg Prod.fst left'
        change (back (true,0)).1=false at bad
        rw [sel] at bad; contradiction)
    refine ⟨hd,coeff_true _ _ ?_⟩
    let x := act (inv b.d) b.u
    have ax : act b.d x=b.u := (inverse_action b.d hd b.u).2
    change bxor b.a (dot x b.v)=true
    cases val : bxor b.a (dot x b.v) with
    | true => rfl
    | false =>
      have same : applyBlock b (true,x)=applyBlock b (false,0) := by
        rw [zero]; simp [applyBlock,SchurRankOne.gate,ax,vx_self,val]
      have bad := congrArg Prod.fst (inj _ _ same)
      contradiction
  · rintro ⟨hd,h⟩
    have eq : b=matrix b.d b.u b.v := by cases b; simp_all [matrix]
    rw [eq]; exact matrix_selected _ hd _ _

/-- Computable selector for all 65,536 four-by-four matrices. -/
def selects (b : Block) := decide (b.d∈gl ∧ b.a=(matrix b.d b.u b.v).a)
theorem selects_spec (b : Block) : selects b=true ↔ Selected b := by
  rw [selection_iff]; simp only [selects,decide_eq_true_eq]

def contribution (w b : Block) := (selects b && !(form w b)).toNat

def actualCount (w : Block) := sumList (fun d : M => sumList (fun u : V => sumList (fun v : V =>
  contribution w ⟨false,u,v,d⟩ + contribution w ⟨true,u,v,d⟩) vectors) vectors) (List.finRange 512)

private theorem both (w : Block) (d : M) (u v : V) :
    contribution w ⟨false,u,v,d⟩ + contribution w ⟨true,u,v,d⟩ =
      if d∈gl then (!form w (matrix d u v)).toNat else 0 := by
  by_cases hd : d∈gl
  · cases eq : (matrix d u v).a
    · have beq : matrix d u v=⟨false,u,v,d⟩ := by rw [←eq]; rfl
      simp [contribution,selects,hd,beq]
    · have beq : matrix d u v=⟨true,u,v,d⟩ := by rw [←eq]; rfl
      simp [contribution,selects,hd,beq]
  · simp [contribution,selects,hd]

private theorem sum_filter {α} (p : α→Bool) (g : α→Nat) (xs : List α) :
    sumList (fun a => if p a then g a else 0) xs = sumList g (xs.filter p) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [h,ih]

theorem count_exact (w : Block) : actualCount w = schurCount w := by
  have per (d : M) : sumList (fun u : V => sumList (fun v : V => contribution w ⟨false,u,v,d⟩ + contribution w ⟨true,u,v,d⟩) vectors) vectors =
      if d∈gl then blockCount w d else 0 := by
    by_cases hd : d∈gl
    · simp only [both,hd,ite_true]; rfl
    · simp [both,hd,sumList_const]
  rw [actualCount,funext per]
  have eq := sum_filter (fun d : M => decide (d∈gl)) (blockCount w) (List.finRange 512)
  simpa only [decide_eq_true_eq,gl_filter,schurCount] using eq

/-- Sharp minimum for the E11 tag, uniformly over all 65,536 possible W. -/
theorem actual_floor (w : Block) : 4608≤actualCount w := by rw [count_exact]; exact schur_floor w

theorem attains : actualCount ⟨false,0,0,1⟩ = 4608 := by
  rw [count_exact,bottom_only _ rfl rfl rfl]
  decide +kernel

end Matmul4x4.Proofs.SchurSelection
