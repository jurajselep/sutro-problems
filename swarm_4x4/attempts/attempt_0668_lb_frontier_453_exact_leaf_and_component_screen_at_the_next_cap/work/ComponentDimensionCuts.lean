import Std
namespace Matmul4x4.Proofs.ComponentDimensionCuts

/-- Arithmetic consequences of a binary distance-four code, including the code
shortened on repeated column types. The physical implication is a separate theorem. -/
def possible (s n u : Nat) : Bool := Id.run do
  if s=0 || u<s || n<u || n<4 || (s≥2 && n<s+4) then return false
  if 2^s*n>2^(n-1) then return false
  let repeated := min u (n-u)
  if s>repeated && 2^(s-repeated)*(u-repeated)>2^(u-repeated-1) then return false
  if s≥2 then
    let m := n-s+2
    if m<6 || (m≤7 && u<s-2+3) then return false
  if s≥3 then
    let m := n-s+3
    if m<7 || (m=7 && u<s-3+7) || (m≤10 && u<s-3+4) then return false
  return true

structure Cell where
  dimension : Fin 13
  slots : Fin 20
  directions : Fin 20

def single (s : Nat) : Nat := if s=1 then 1 else 0
def valid (delta : Nat) (c : Cell) : Prop :=
  possible c.dimension c.slots c.directions=true ∧ c.slots.val≤c.dimension.val+4-single c.dimension+delta

private theorem tight : ∀ s : Fin 13, ∀ n u : Fin 20, possible s n u=true →
    n.val≤s.val+4-single s → 6*s.val≤n.val+2*u.val := by
  set_option maxRecDepth 32000 in set_option maxHeartbeats 10000000 in decide +kernel
private theorem loose : ∀ s : Fin 13, ∀ n u : Fin 20, possible s n u=true →
    n.val≤s.val+4-single s+2 → 19*s.val+31≤7*u.val+8*n.val+11*single s := by
  set_option maxRecDepth 32000 in set_option maxHeartbeats 10000000 in decide +kernel

def sum (cells : List Cell) (weight : Cell → Nat) := (cells.map weight).sum
theorem tight_sum (cells : List Cell) (h : ∀ c∈cells, valid 0 c) :
    6*sum cells (fun c => c.dimension.val) ≤ sum cells (fun c => c.slots.val) +
      2*sum cells (fun c => c.directions.val) := by
  induction cells with
  | nil => simp [sum]
  | cons c cs ih =>
    have tail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨good,budget⟩ := h c (List.Mem.head _)
    have localCut := tight _ _ _ good budget
    simp only [sum,List.map_cons,List.sum_cons] at *; omega

theorem loose_sum (cells : List Cell) (h : ∀ c∈cells, valid 2 c) :
    19*sum cells (fun c => c.dimension.val)+31*cells.length ≤ 7*sum cells (fun c => c.directions.val) +
      8*sum cells (fun c => c.slots.val)+11*sum cells (fun c => single c.dimension) := by
  induction cells with
  | nil => simp [sum]
  | cons c cs ih =>
    have tail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    obtain ⟨good,budget⟩ := h c (List.Mem.head _)
    have localCut := loose _ _ _ good budget
    simp only [sum,List.map_cons,List.sum_cons,List.length_cons] at *; omega

theorem exclude (cs : List Cell) (dim : sum cs (fun c => c.dimension.val)=32)
    (dirs : sum cs (fun c => c.directions.val)≤46)
    (cases : ((∀ c∈cs, valid 0 c) ∧ sum cs (fun c => c.slots.val)≤78) ∨
      ((∀ c∈cs, valid 2 c) ∧ sum cs (fun c => c.slots.val)≤80 ∧ 12≤cs.length ∧
       sum cs (fun c => single c.dimension)≤2 ∧ sum cs (fun c => c.directions.val)≤44)) : False := by
  rcases cases with ⟨h,n⟩ | ⟨h,n,k,f,u⟩
  · have := tight_sum cs h; omega
  · have := loose_sum cs h; omega

#print axioms exclude
end Matmul4x4.Proofs.ComponentDimensionCuts
