import Matmul4x4.Proofs.NearSpanBranch
import Matmul4x4.Proofs.PairedCycleBudget
import Matmul4x4.Proofs.ContractedEndpointBudget

namespace Matmul4x4.Proofs.SharedNearBudget

open Matmul4x4.Spec Algebra Pigeonhole CharacterRows CharacterIntersection TaggedAdjacency
open EndpointStarBudget GlobalEndpointBudget PhysicalCharacterBudget SharedImageLeaf
open ContractedEndpointBudget


private theorem scale_right {V : Type} (xs : List V) (n : Nat) (w : V → Nat) :
    sumList (fun x => w x * n) xs = sumList w xs * n := by
  induction xs <;> simp [sumList, Nat.add_mul, *]

variable [DecidableEq LinVec]

/-- The same active lists used for the physical leaf failures determine how
much branch capacity can be spent by the frequent stars at tight visibility. -/
theorem tight_near (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (cover : ∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks)
    (used : ∀ k ∈ ks, 0 < degree rs k)
    (c : Nat) (hc : c ≤ C rs ks)
    (failed : (f : F) → List (Fin (active rs f ks).length))
    (ndf : ∀ f, (failed f).Nodup)
    (miss : ∀ f, ∀ i ∈ failed f, MissedLeaf (active rs f ks) f rs i)
    (tight : let size := fun f => (active rs f ks).length
      480 + 2 * (major size).length + (near size).length + 2 * B rs ks + c + 8 * Z rs ks =
        4 * ks.length + 8 * rs.length) :
    let fs := near (fun f => (active rs f ks).length)
    let u := fs.length
    sumList (fun f => (failed f).length) fs + c * (2 * u - min (min (2 * u) (u + 1)) 6) ≤
      (2 + B rs ks) * u := by
  dsimp only
  let fs := near (fun f => (active rs f ks).length)
  let u := fs.length
  let gs := NearSpanBranch.generators fs
  let discount := 2 * u - min (min (2 * u) (u + 1)) 6
  let penalty := fun k => b2n (decide (4 ≤ degree rs k)) * discount
  let cap := fun k => NearSpanBranch.capacity (tags rs k) fs gs
  have full := ((ContractedEndpointBudget.profile ks rs nd he cover used c hc failed ndf miss).2.2.2.2 tight).1
  have local_caps := sumList_le (fun k => cap k + penalty k)
    (fun k => (degree rs k - 2) * u) ks (by
    intro k hk
    by_cases h : 4 ≤ degree rs k
    · obtain ⟨four, wide⟩ := full k hk h
      have ht : (tags rs k).length = 4 := four
      have hcap : cap k ≤ min (min (2 * u) (u + 1)) 6 := by
        dsimp only [cap, NearSpanBranch.capacity]
        rw [ite_eq_left ⟨ht, Nat.le_of_eq wide.symm⟩, ht]
        split
        · rename_i short
          have small : gs.length ≤ 3 := short
          have bit : b2n (fs.any (fun f => ((List.filter (charBit f) (tags rs k)).length == 4))) ≤ 1 := by
            unfold b2n
            split <;> decide
          omega
        · omega
      simp [penalty, b2n, four, discount]
      omega
    · have hn : ¬ ((tags rs k).length = 4 ∧ 15 ≤ weight (tags rs k)) :=
        fun hp => h (Nat.le_of_eq hp.1.symm)
      dsimp only [cap, NearSpanBranch.capacity]
      rw [ite_eq_right hn]
      simp [penalty, b2n, degree, u, show ¬4 ≤ (tags rs k).length from h])
  rw [sumList_add, scale_right ks u (fun k => degree rs k - 2)] at local_caps
  have hp : sumList penalty ks = C rs ks * discount := by
    dsimp only [penalty, C]
    rw [scale_right, count_indicator]
  rw [hp] at local_caps
  have hsum := NearSpanBranch.physical_failures ks rs nd he cover gs failed ndf miss
    (NearSpanBranch.generators_cover fs)
  change sumList (fun f => (failed f).length) fs ≤ 2 * u + sumList cap ks at hsum
  change sumList cap ks + C rs ks * discount ≤ B rs ks * u at local_caps
  change sumList (fun f => (failed f).length) fs + c * discount ≤ (2 + B rs ks) * u
  have hmono := Nat.mul_le_mul_right discount hc
  rw [Nat.add_mul]
  omega

/-- On one exact slot graph, a paired selector either sees no square edge
or consumes a near character when all non-near active adjacencies are injective. -/
theorem paired_dark_or_near (rs other : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (a b c d : LinVec) (A B C E : Fin 16) (distinct : [a,b,c,d].Nodup)
    (perm : rs.Perm (PairedCycleBudget.squareRows a b c d A B C E ++ other))
    (offside : ∀ r ∈ other, r.u ≠ a ∧ r.v ≠ a ∧ r.u ≠ c ∧ r.v ≠ c)
    (cover : ∀ r ∈ rs, r.u ∈ ks ∧ r.v ∈ ks)
    (full : ∀ f : Fin 16, f ≠ 0 → (active rs f ks).length ≠ 33 →
      ∀ w : Cube (active rs f ks).length,
        act (adjacency (active rs f ks) f rs) w = (fun _ => false) → w = fun _ => false) :
    3 ≤ ((finList 16).filter (fun f =>
      f != 0 && !charBit f A && !charBit f B && !charBit f C && !charBit f E)).length +
      (near (fun f => (active rs f ks).length)).length := by
  let paired := fun f : Fin 16 =>
    f != 0 && (charBit f A == charBit f B) && (charBit f C == charBit f E)
  let dark := fun f : Fin 16 =>
    f != 0 && !charBit f A && !charBit f B && !charBit f C && !charBit f E
  let close := fun f : Fin 16 => decide ((active rs f ks).length = 33)
  have h := sumList_le (fun f => b2n (paired f))
      (fun f => b2n (dark f) + b2n (close f)) (finList 16) (by
    intro f _
    by_cases hp : paired f
    · have hs := hp
      simp only [paired, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hs
      obtain ⟨⟨nonzero, first⟩, last⟩ := hs
      by_cases lit : charBit f A = true ∨ charBit f C = true
      · obtain ⟨w, hn, hw⟩ := PairedCycleBudget.lit_square_on_active
          rs other ks f nd a b c d A B C E distinct perm offside cover first last lit
        have hc : (active rs f ks).length = 33 := by
          apply Classical.byContradiction
          intro he
          exact hn (full f nonzero he w hw)
        simp [b2n, hp, close, hc]
      · have offA : charBit f A = false := by cases h : charBit f A <;> simp_all
        have offC : charBit f C = false := by cases h : charBit f C <;> simp_all
        have offB := first.symm.trans offA
        have offE := last.symm.trans offC
        simp [b2n, hp, dark, nonzero, offA, offB, offC, offE]
    · simp [b2n, hp])
  rw [sumList_add, count_indicator, count_indicator, count_indicator] at h
  exact Nat.le_trans (PairedCycleBudget.paired_selectors A B C E) h

end Matmul4x4.Proofs.SharedNearBudget
