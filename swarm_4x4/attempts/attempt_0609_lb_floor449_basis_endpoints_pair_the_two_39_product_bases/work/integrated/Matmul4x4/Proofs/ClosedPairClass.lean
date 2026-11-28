import Matmul4x4.Proofs.SaturatedIncidence
import Matmul4x4.Proofs.FourMaskWords

namespace Matmul4x4.Proofs.ClosedPairClass
open Pigeonhole Algebra CharacterRows CharacterIntersection InverseLeaf SharedImageLeaf TaggedAdjacency
open FourMaskSound
abbrev Tag := Fin 16

def entryKey (t l : Tag) := 16*t.val+l.val

def partner (t l : Tag) :=
  (#[256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,212,256,256,256,196,256,256,256,256,256,256,256,256,256,115,83,256,256,256,256,256,256,256,256,256,256,162,256,146,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,256,241,177,256,256,256,256,256,42,256,256,256,256,256,122,256,256,256,256,256,256,256,256,256,256,256,256,238,256,142,256,256,256,256,256,256,256,256,256,256,41,256,256,256,256,256,256,89,256,256,256,256,256,256,256,256,256,256,256,232,256,256,256,256,256,256,256,104,256,256,256,55,256,256,167,256,256,256,256,256,256,256,256,256,256,256,256,53,256,256,256,256,149,256,256,256,256,256,256,256,256,256,77,256,256,256,256,256,256,256,256,256,256,253,256,256,256,256,256,256,256,31,256,256,256,256,256,256,223,256,256,256,256,256,256,256,256,27,256,256,256,256,256,256,256,256,256,256,203,256,256,256,256,256,256,256,256,134,256,256,256,256,256,102,256,256,76,256,256,256,256,256,256,256,256,256,256,256,188,256,256] : Array Nat)[entryKey t l]?.getD 256

private abbrev rowOK (t : Tag) := ∀ l u k : Tag, t.val ≠ 0 → u.val ≠ 0 → t ≠ u →
  pairOK 65534 t l u k = true → partner t l = entryKey u k

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000

private theorem row0 : rowOK 0 := by decide +kernel
private theorem row1 : rowOK 1 := by decide +kernel
private theorem row2 : rowOK 2 := by decide +kernel
private theorem row3 : rowOK 3 := by decide +kernel
private theorem row4 : rowOK 4 := by decide +kernel
private theorem row5 : rowOK 5 := by decide +kernel
private theorem row6 : rowOK 6 := by decide +kernel
private theorem row7 : rowOK 7 := by decide +kernel
private theorem row8 : rowOK 8 := by decide +kernel
private theorem row9 : rowOK 9 := by decide +kernel
private theorem row10 : rowOK 10 := by decide +kernel
private theorem row11 : rowOK 11 := by decide +kernel
private theorem row12 : rowOK 12 := by decide +kernel
private theorem row13 : rowOK 13 := by decide +kernel
private theorem row14 : rowOK 14 := by decide +kernel
private theorem row15 : rowOK 15 := by decide +kernel

/-- At every ordinary selector, the two independent incident tags and their
inverse labels obey a matching: one end label fixes the other end label. -/
theorem unique_partner (t : Tag) : rowOK t := by
  match t with
  | ⟨0,_⟩ => exact row0
  | ⟨1,_⟩ => exact row1
  | ⟨2,_⟩ => exact row2
  | ⟨3,_⟩ => exact row3
  | ⟨4,_⟩ => exact row4
  | ⟨5,_⟩ => exact row5
  | ⟨6,_⟩ => exact row6
  | ⟨7,_⟩ => exact row7
  | ⟨8,_⟩ => exact row8
  | ⟨9,_⟩ => exact row9
  | ⟨10,_⟩ => exact row10
  | ⟨11,_⟩ => exact row11
  | ⟨12,_⟩ => exact row12
  | ⟨13,_⟩ => exact row13
  | ⟨14,_⟩ => exact row14
  | ⟨15,_⟩ => exact row15
  | ⟨n+16,h⟩ => omega

theorem joint_selector : ∀ (t u : Tag), t.val ≠ 0 → u.val ≠ 0 → t ≠ u →
    ∃ f : Tag, 0 < f.val ∧ charBit f t = true ∧ charBit f u = true := by decide +kernel

private theorem coord {α : Type} [DecidableEq α] (xs : List α) (hn : xs.Nodup)
    (i : α) (v : α → Bool) :
    parity xs (fun j => decide (i=j) && v j) = (decide (i∈xs) && v i) := by
  induction xs with
  | nil => simp
  | cons j xs ih =>
    rw [parity_cons, ih (List.nodup_cons.mp hn).2]
    by_cases h : i=j
    · subst j; simp [(List.nodup_cons.mp hn).1,bxor_false]
    · simp [h,false_bxor]

private theorem dot_unit (v : Cube 32) (j : Fin 32) : dot v (unit j)=v j := by
  unfold dot unit
  calc
    _ = parity (finList 32) (fun i => decide (j=i) && v i) := by
      apply parity_congr
      intro i _
      rw [Bool.beq_eq_decide_eq,Bool.and_comm]
    _ = _ := by simpa [mem_finList] using coord (finList 32) (by decide) j v

/-- A nonempty set whose indicator has even incident parity at every
selected operand is impossible on a saturated selector of the physical trace. -/
theorem no_closed (rs : List Row) (ks : List LinVec) [DecidableEq LinVec]
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (forms : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (f : Tag) (nz : 0<f.val) (sat : (active rs f ks).length=32)
    (w : Cube (active rs f ks).length) (i : Fin (active rs f ks).length)
    (nonempty : w i=true)
    (closed : act (transpose (adjacency (active rs f ks) f rs)) w = fun _ => false) : False := by
  let M := adjacency (active rs f ks) f rs
  let X := directions (active rs f ks)
  have factor := (factorization rs f (active rs f ks) (active_cover rs f ks cover)).trans (forms f)
  have eq := SaturatedIncidence.square_inverse sat f nz M X factor (unit i)
  have h := congrArg (dot w) eq
  rw [dot_act, closed] at h
  have one : ∀ {n}, n=32 → ∀ (v : Cube n) (k : Fin n), dot v (unit k)=v k := by
    intro n hn
    subst n
    exact dot_unit
  rw [one sat,nonempty] at h
  simp [dot] at h

/-- In a saturated selector, a nonempty class cannot be separated from
its complement by every edge and have even incident parity throughout. -/
theorem no_even_class (rs : List Row) (ks : List LinVec) [DecidableEq LinVec]
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (forms : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (f : Tag) (nz : 0<f.val) (sat : (active rs f ks).length=32)
    (w : Cube (active rs f ks).length) (i : Fin (active rs f ks).length)
    (nonempty : w i=true)
    (same : ∀ j k, adjacency (active rs f ks) f rs k j = true → w k=w j)
    (even : ∀ j, w j=true →
      parity (finList (active rs f ks).length) (fun k => adjacency (active rs f ks) f rs k j)=false) :
    False := by
  apply no_closed rs ks cover forms f nz sat w i nonempty
  funext j
  unfold act transpose
  cases hj : w j with
  | false =>
    refine Eq.trans ?_ (parity_false (finList (active rs f ks).length))
    apply parity_congr
    intro k _
    cases bit : adjacency (active rs f ks) f rs k j with
    | false => rfl
    | true => simp [same j k bit,hj]
  | true =>
    apply Eq.trans _ (even j hj)
    apply parity_congr
    intro k _
    cases bit : adjacency (active rs f ks) f rs k j with
    | false => rfl
    | true => simp [same j k bit,hj]

#print axioms no_even_class
#print axioms unique_partner
#print axioms no_closed
end Matmul4x4.Proofs.ClosedPairClass
