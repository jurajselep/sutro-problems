import Matmul4x4.Proofs.CharacterRows
import Matmul4x4.Proofs.FourMaskWords

namespace Matmul4x4.Proofs.DirectionInventory
open Pigeonhole CharacterRows
abbrev F := Fin 16

def xorTag (t u : F) : F := Fin.ofNat 16 (t.val ^^^ u.val)
def aug : List F → List F
  | [t] => [t,t]
  | [t,u] => [t,u,xorTag t u]
  | _ => []

def hits (f : F) (xs : List F) := sumList (fun t => b2n (charBit f t)) xs
def occupancy (vs : List (List F)) (f : F) := sumList (fun ts => b2n (ts.any (charBit f))) vs
def multiplicity (t : F) (xs : List F) := sumList (fun s => b2n (s==t)) xs
def onHalf (t : F) (g : F → Nat) :=
  sumList (fun f => if charBit f t then g f else 0) (finList 16)
def total (g : F → Nat) := sumList g (finList 16)

private theorem entry : ∀ (f t u : F),
    2*b2n (charBit f t || charBit f u) =
      b2n (charBit f t)+b2n (charBit f u)+b2n (charBit f (xorTag t u)) := by decide +kernel

private theorem double_one (f : F) (ts : List F) (small : ts.length=1 ∨ ts.length=2) :
    2*b2n (ts.any (charBit f)) = hits f (aug ts) := by
  cases ts with
  | nil => simp at small
  | cons t rest =>
    cases rest with
    | nil => simp [hits,aug]; omega
    | cons u tail =>
      have nil : tail=[] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at small; omega)
      subst tail
      simpa [hits,aug,Nat.add_assoc] using entry f t u

theorem doubled (vs : List (List F)) (small : ∀ ts∈vs, ts.length=1 ∨ ts.length=2) (f : F) :
    hits f (vs.flatMap aug)=2*occupancy vs f := by
  induction vs with
  | nil => rfl
  | cons ts rest ih =>
    have one := double_one f ts (small ts (by simp))
    have more := ih (fun x hx => small x (List.mem_cons_of_mem _ hx))
    simp only [List.flatMap_cons,hits,sumList_append] at one more ⊢
    simp only [occupancy,sumList_cons] at more ⊢
    omega

private theorem half_add (t : F) (a b : F → Nat) :
    onHalf t (fun f => a f + b f) = onHalf t a + onHalf t b := by
  unfold onHalf
  rw [←sumList_add]
  apply congrArg (fun g => sumList g (finList 16))
  funext x
  cases charBit x t <;> rfl

private theorem column : ∀ (t u : F), 0<t.val →
    2*onHalf t (fun f => b2n (charBit f u)) =
      total (fun f => b2n (charBit f u)) + 8*b2n (u==t) := by
  set_option maxRecDepth 16000 in decide +kernel

/-- Inverting the nonzero four-bit incidence matrix recovers one tag
count from the fifteen selector occupancies. -/
theorem invert (t : F) (nz : 0<t.val) (xs : List F) :
    2*onHalf t (fun f => hits f xs) = total (fun f => hits f xs) + 8*multiplicity t xs := by
  induction xs with
  | nil => simp [hits,onHalf,total,multiplicity,sumList_const]
  | cons u rest ih =>
    change 2*onHalf t (fun f => b2n (charBit f u)+hits f rest) =
      total (fun f => b2n (charBit f u)+hits f rest) + 8*(b2n (u==t)+multiplicity t rest)
    rw [half_add]
    have eq := column t u nz
    unfold total at *
    rw [sumList_add]
    omega

def floor1738 (f : F) := if f.val=0 then 0 else 32 + 2*b2n ((1738:Nat).testBit f.val)
def target (t : F) := 5 + onHalf t (fun f => b2n ((1738:Nat).testBit f.val))

private theorem target_eq : ∀ (t : F), 0<t.val →
    2*onHalf t (fun f => 2*floor1738 f) = total (fun f => 2*floor1738 f)+8*target t := by
  set_option maxRecDepth 16000 in decide +kernel

/-- The last 36-product profile has exactly the inventories represented
by the point-line equations in the integer model. -/
theorem identified (vs : List (List F)) (small : ∀ ts∈vs, ts.length=1 ∨ ts.length=2)
    (spectrum : ∀ f, occupancy vs f = floor1738 f) (t : F) (nz : 0<t.val) :
    multiplicity t (vs.flatMap aug)=target t := by
  have vector : (fun f => hits f (vs.flatMap aug)) = (fun f => 2*floor1738 f) := by
    funext f
    rw [doubled vs small f,spectrum]
  have eq := invert t nz (vs.flatMap aug)
  rw [vector] at eq
  have val := target_eq t nz
  omega

#print axioms identified
end Matmul4x4.Proofs.DirectionInventory
