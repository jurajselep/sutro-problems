import Matmul4x4.Proofs.DirectionInventory
import Matmul4x4.Proofs.GlobalEndpointBudget

namespace Matmul4x4.Proofs.OddSelectorSpectrum
open Pigeonhole Algebra CharacterRows CharacterIntersection TaggedAdjacency GlobalEndpointBudget
open DirectionInventory
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

private theorem single : ∀ t a : F, (onHalf t (fun f => b2n (charBit f a)))%2=0 := by decide +kernel
private theorem pair : ∀ t a b : F, (onHalf t (fun f => b2n (charBit f a || charBit f b)))%2=0 := by decide +kernel

private theorem plus (t : F) (a b : F → Nat) :
    onHalf t (fun f => a f+b f)=onHalf t a + onHalf t b := by
  unfold onHalf
  rw [←sumList_add]
  apply congrArg (fun g => sumList g (finList 16))
  funext f
  cases charBit f t <;> rfl

/-- Every half of the selector space contains an even total occupancy
for a graph whose degrees are one or two. -/
theorem even (vs : List (List F)) (small : ∀ ts∈vs,ts.length=1 ∨ ts.length=2) (t : F) :
    onHalf t (occupancy vs)%2=0 := by
  induction vs with
  | nil => simp [onHalf,occupancy,sumList_const]
  | cons ts rest ih =>
    have h := ih (fun xs hx => small xs (.tail _ hx))
    change (onHalf t (fun f => b2n (ts.any (charBit f))+occupancy rest f))%2=0
    rw [plus]
    have len := small ts (.head _)
    have k : (onHalf t (fun f => b2n (ts.any (charBit f))))%2=0 := by
      match ts with
      | [a] => simpa using single t a
      | [a,b] => simpa using pair t a b
      | [] | _::_::_::_ => simp at len
    omega

private theorem coord : ∀ t a : F, onHalf t (fun f => b2n (f==a)) = b2n (charBit a t) := by decide +kernel
private theorem distinguish : ∀ a b : F, a.val≠0 → b.val≠0 → a≠b →
    ∃ t : F, charBit a t=true ∧ charBit b t=false := by decide +kernel

/-- In particular there cannot be precisely two distinct nonzero selectors
with odd occupancies. This statement does not require any naming of the
remaining selectors or any inverse product labels. -/
theorem no_two (vs : List (List F)) (small : ∀ ts∈vs,ts.length=1 ∨ ts.length=2)
    (a b : F) (a0 : a.val≠0) (b0 : b.val≠0) (ab : a≠b)
    (odds : ∀ f, occupancy vs f % 2=b2n (f==a)+b2n (f==b)) : False := by
  obtain ⟨t,ta,tb⟩ := distinguish a b a0 b0 ab
  let g := fun f => occupancy vs f / 2
  have split : occupancy vs=(fun f => (g f+g f)+(b2n (f==a)+b2n (f==b))) := by
    funext f
    have h := odds f
    dsimp only [g]; omega
  have h := even vs small t
  rw [split,plus,plus,plus,coord,coord,ta,tb] at h
  simp [b2n] at h
  omega

private theorem mapping {α β : Type} (xs : List α) (a : α → β) (p : β → Nat) :
    sumList p (xs.map a)=sumList (fun x => p (a x)) xs := by induction xs <;> simp [sumList, *]

theorem physical [DecidableEq LinVec] (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (small : ∀ x∈ks,(tags rs x).length=1 ∨ (tags rs x).length=2)
    (a b : F) (a0 : a.val≠0) (b0 : b.val≠0) (ab : a≠b)
    (odds : ∀ f, (active rs f ks).length % 2=b2n (f==a)+b2n (f==b)) : False := by
  let vs := ks.map (tags rs)
  apply no_two vs (by intro ts h; obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h; exact small x hx) a b a0 b0 ab
  intro f
  have eq : occupancy vs f=(active rs f ks).length := by
    simp only [vs,occupancy,mapping,active,active_filter ks _ nd,count_indicator,tags]
  rw [eq]; exact odds f

#print axioms physical
end Matmul4x4.Proofs.OddSelectorSpectrum
