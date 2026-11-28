import Matmul4x4.Proofs.SpaceTime

namespace Matmul4x4.Proofs.ResidualRankPorts

open Matmul4x4.Spec Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.Pigeonhole
open Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.TierDecomp

/-- Least size of a generator list for the row space of an alternating form. -/
def ExactRank (q : QuadForm) (r : Nat) : Prop :=
  ImDimLe q r ∧ ∀ n, ImDimLe q n → r ≤ n

theorem rank_unique {q : QuadForm} {r s : Nat}
    (hr : ExactRank q r) (hs : ExactRank q s) : r = s :=
  Nat.le_antisymm (hr.2 s hs.1) (hs.2 r hr.1)

theorem zero_rank : ExactRank qZero 0 :=
  ⟨imDimLe_zero, fun _ _ => Nat.zero_le _⟩

private theorem recover_left (u v : QuadForm) : qAdd (qAdd u v) v = u := by
  funext i j
  unfold qAdd
  cases u i j <;> cases v i j <;> rfl

private theorem recover_right (u v : QuadForm) : qAdd (qAdd u v) u = v := by
  funext i j
  unfold qAdd
  cases u i j <;> cases v i j <;> rfl

/-- The three triangle inequalities may be imposed simultaneously on every
    linear projection of the forms, including the sixteen output blocks. -/
theorem rank_triangle {u v z : QuadForm} {ru rv rz : Nat}
    (hu : ExactRank u ru) (hv : ExactRank v rv) (hz : ExactRank z rz)
    (he : z = qAdd u v) : rz ≤ ru + rv ∧ ru ≤ rz + rv ∧ rv ≤ rz + ru := by
  subst z
  exact ⟨hz.2 _ (imDimLe_add hu.1 hv.1),
    hu.2 _ (recover_left u v ▸ imDimLe_add hz.1 hv.1),
    hv.2 _ (recover_right u v ▸ imDimLe_add hz.1 hu.1)⟩

def QuadraticLinear (restrict : QuadForm → QuadForm) : Prop :=
  restrict qZero = qZero ∧
    ∀ q r, restrict (qAdd q r) = qAdd (restrict q) (restrict r)

theorem projected_merge_rank {restrict : QuadForm → QuadForm}
    (h : QuadraticLinear restrict) {q r : QuadForm} {a b c : Nat}
    (hq : ExactRank (restrict q) a) (hr : ExactRank (restrict r) b)
    (hs : ExactRank (restrict (qAdd q r)) c) :
    c ≤ a + b ∧ a ≤ c + b ∧ b ≤ c + a :=
  rank_triangle hq hr hs (h.2 q r)

theorem mask_linear (mask : Fin 32 → Fin 32 → Bool) :
    QuadraticLinear (fun form i j => mask i j && form i j) := by
  constructor
  · funext i j
    simp [qZero]
  · intro u v
    funext i j
    change (mask i j && bxor (u i j) (v i j)) =
      bxor (mask i j && u i j) (mask i j && v i j)
    cases mask i j <;> cases u i j <;> cases v i j <;> rfl

theorem nonzero_sum_addresses_distinct {m : Mem} {a b : Nat} {u v : Poly}
    (ha : memGet m a = some u) (hb : memGet m b = some v)
    (hn : qAdd (qOfPoly u) (qOfPoly v) ≠ qZero) : a ≠ b := by
  rintro rfl
  rw [ha, Option.some.injEq] at hb
  subst v
  exact hn (quadXorMod.add_self _)

/-- Two nonzero operands at distinct addresses cannot both be cheap if
    the current memory offers at most one cheap quadratic source. -/
theorem merge_expensive {S a b : Nat} {m : Mem} {u v : Poly}
    {restrict : QuadForm → QuadForm}
    (hLinear : QuadraticLinear restrict)
    (ha : memGet m a = some u) (hb : memGet m b = some v)
    (hu : restrict (qOfPoly u) ≠ qZero) (hv : restrict (qOfPoly v) ≠ qZero)
    (hn : restrict (qAdd (qOfPoly u) (qOfPoly v)) ≠ qZero)
    (oneCheap : ∀ x y s t, x ≤ S → y ≤ S →
      memGet m x = some s → memGet m y = some t →
      restrict (qOfPoly s) ≠ qZero → restrict (qOfPoly t) ≠ qZero → x = y) :
    1 ≤ readPredCount isQNonZero S m [a,b] := by
  have hd := nonzero_sum_addresses_distinct ha hb (fun h => hn (h ▸ hLinear.1))
  have hpu : isQNonZero u := fun h => hu (h ▸ hLinear.1)
  have hpv : isQNonZero v := fun h => hv (h ▸ hLinear.1)
  by_cases hia : S < a
  · simp [readPredCount, sumList_cons, ha, hb, hia, hpu, b2n]
  · have hib : S < b := by
      by_cases h : S < b
      · exact h
      · exact False.elim (hd (oneCheap a b u v (by omega) (by omega) ha hb hu hv))
    simp [readPredCount, sumList_cons, ha, hb, hia, hib, hpv, b2n]

/-- Three settled output cells annihilated by the projection leave at most
    one cheap cell for a projected binary merge. -/
theorem four_cell_merge {m : Mem} {a b x y z : Nat} {u v sx sy sz : Poly}
    {restrict : QuadForm → QuadForm} (hLinear : QuadraticLinear restrict)
    (zero : memGet m 0 = none)
    (hx : 1 ≤ x ∧ x ≤ 4) (hy : 1 ≤ y ∧ y ≤ 4) (hz : 1 ≤ z ∧ z ≤ 4)
    (distinct : x ≠ y ∧ x ≠ z ∧ y ≠ z)
    (mx : memGet m x = some sx) (my : memGet m y = some sy) (mz : memGet m z = some sz)
    (px : restrict (qOfPoly sx) = qZero) (py : restrict (qOfPoly sy) = qZero)
    (pz : restrict (qOfPoly sz) = qZero)
    (ma : memGet m a = some u) (mb : memGet m b = some v)
    (pu : restrict (qOfPoly u) ≠ qZero) (pv : restrict (qOfPoly v) ≠ qZero)
    (pn : restrict (qAdd (qOfPoly u) (qOfPoly v)) ≠ qZero) :
    1 ≤ readPredCount isQNonZero 4 m [a,b] := by
  apply merge_expensive hLinear ma mb pu pv pn
  have outside : ∀ c w, memGet m c = some w → restrict (qOfPoly w) ≠ qZero →
      0 < c ∧ c ≠ x ∧ c ≠ y ∧ c ≠ z := by
    intro c w hm hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_cases hc : c = 0
      · rw [hc, zero] at hm
        contradiction
      · omega
    · rintro rfl
      rw [mx, Option.some.injEq] at hm
      exact hp (hm ▸ px)
    · rintro rfl
      rw [my, Option.some.injEq] at hm
      exact hp (hm ▸ py)
    · rintro rfl
      rw [mz, Option.some.injEq] at hm
      exact hp (hm ▸ pz)
  intro c d s t hc hd mc md ps pt
  obtain ⟨cp, cx, cy, cz⟩ := outside c s mc ps
  obtain ⟨dp, dx, dy, dz⟩ := outside d t md pt
  omega

/-- Restricting both indices to a set of variables preserves the rank-two
    bound for newly multiplied roots. -/
theorem principal_wedge_rank (keep : Fin 32 → Bool) (u v : LinVec) :
    ImDimLe (fun i j => (keep i && keep j) && wedge u v i j) 2 := by
  have h : (fun i j => (keep i && keep j) && wedge u v i j) =
      wedge (fun i => keep i && u i) (fun i => keep i && v i) := by
    funext i j
    change ((keep i && keep j) && bxor (u i && v j) (u j && v i)) =
      bxor ((keep i && u i) && (keep j && v j)) ((keep j && u j) && (keep i && v i))
    cases keep i <;> cases keep j <;> simp [bxor]
  rw [h]
  exact imDimLe_wedge _ _

private theorem combination_rank {roots : List QuadForm} (cap : Nat)
    (h : ∀ q ∈ roots, ImDimLe q cap) (mask : Nat) :
    ImDimLe (comb quadXorMod roots mask) (cap * roots.length) := by
  induction roots generalizing mask with
  | nil =>
    simpa [comb, quadXorMod] using imDimLe_zero
  | cons q tail ih =>
    have hq := h q (List.mem_cons_self)
    have ht := ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')) (mask / 2)
    simp only [comb, List.length_cons, Nat.mul_succ]
    split
    · rw [Nat.add_comm]
      exact imDimLe_add hq ht
    · exact imDimLe_mono (Nat.le_add_right _ _) ht

/-- A two-input demand expansion replaces a distinguished demanded value by
    its nonzero parents. Deduplicating demands can only reduce length. -/
inductive DemandTrace (α : Type) [BEq α] [LawfulBEq α] :
    List α → List α → Nat → Prop
  | done (pending : List α) : DemandTrace α pending pending 0
  | expand {v : α} {pending parents next roots : List α} {merges : Nat}
      (demanded : v ∈ pending)
      (arity : 1 ≤ parents.length ∧ parents.length ≤ 2)
      (after : next.length ≤ (pending.erase v ++ parents).length)
      (tail : DemandTrace α next roots merges) :
      DemandTrace α pending roots (merges + (parents.length - 1))

theorem root_count_le {α : Type} [BEq α] [LawfulBEq α]
    {pending roots : List α} {merges : Nat}
    (trace : DemandTrace α pending roots merges) :
    roots.length ≤ pending.length + merges := by
  induction trace with
  | done => simp
  | expand demanded arity after _ ih =>
    rw [List.length_append, List.length_erase_of_mem demanded] at after
    have hm := List.length_pos_of_mem demanded
    omega

/-- With one free cheap cell, every binary demand expansion costs an expensive
    read. A rank class supported on roots of rank at most `cap` can therefore
    have rank at most `cap * (expensive + 1)`. -/
theorem one_cell_rank {α : Type} [BEq α] [LawfulBEq α] {out : α}
    {roots : List α} {merges expensive cap rank : Nat}
    (trace : DemandTrace α [out] roots merges) (charge : merges ≤ expensive)
    (forms : α → QuadForm)
    (hcap : ∀ a ∈ roots, ImDimLe (forms a) cap)
    (hs : InSpan quadXorMod (roots.map forms) (forms out))
    (hr : ExactRank (forms out) rank) :
    rank ≤ cap * (expensive + 1) := by
  obtain ⟨mask, _, he⟩ := hs
  have hbound := combination_rank cap (roots := roots.map forms) (by
    intro q hq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    exact hcap a ha) mask
  rw [he, List.length_map] at hbound
  have hn := root_count_le trace
  simp only [List.length_singleton] at hn
  exact Nat.le_trans (hr.2 _ hbound) (Nat.mul_le_mul_left _ (by omega))

private theorem weighted_combination_rank (roots : List QuadForm) (bounds : QuadForm → Nat)
    (h : ∀ q ∈ roots, ImDimLe q (bounds q)) (mask : Nat) :
    ImDimLe (comb quadXorMod roots mask) (sumList bounds roots) := by
  induction roots generalizing mask with
  | nil => simpa [comb, quadXorMod, sumList] using imDimLe_zero
  | cons q tail ih =>
    have hq := h q (List.mem_cons_self)
    have ht := ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq')) (mask / 2)
    rw [sumList_cons]
    simp only [comb]
    split
    · exact imDimLe_add hq ht
    · exact imDimLe_mono (Nat.le_add_left _ _) ht

/-- A sum of rank capacities that permits at most one expensive read can use
    at most two distinct roots in a single-output demand trace. -/
theorem two_roots_obstruction {α : Type} [BEq α] [LawfulBEq α] {out : α}
    {roots : List α} {merges expensive rank : Nat}
    (trace : DemandTrace α [out] roots merges) (charge : merges ≤ expensive)
    (forms : α → QuadForm) (bounds : QuadForm → Nat)
    (hcap : ∀ a ∈ roots, ImDimLe (forms a) (bounds (forms a)))
    (hs : InSpan quadXorMod (roots.map forms) (forms out))
    (hr : ExactRank (forms out) rank)
    (small : roots.length ≤ 2 → sumList bounds (roots.map forms) < rank) :
    2 ≤ expensive := by
  have hn := root_count_le trace
  simp only [List.length_singleton] at hn
  by_cases he : expensive ≤ 1
  · obtain ⟨mask, _, hm⟩ := hs
    have hw := weighted_combination_rank (roots.map forms) bounds (by
      intro q hq
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
      exact hcap a ha) mask
    rw [hm] at hw
    have low := small (by omega)
    have high := hr.2 _ hw
    omega
  · omega

/-- Required two-port gates bound the cheap/expensive totals jointly. If at
    most `bothCheap` such gates can use two cheap ports, the balance needs
    an expensive read. The symmetric inequality uses `bothExpensive`. -/
theorem tier_quota {cheap expensive merges bothCheap bothExpensive
    mixed cheapOnly expensiveOnly : Nat}
    (gateCover : merges ≤ mixed + cheapOnly + expensiveOnly)
    (cheapCap : cheapOnly ≤ bothCheap) (expensiveCap : expensiveOnly ≤ bothExpensive)
    (cheapReads : mixed + 2 * cheapOnly ≤ cheap)
    (expensiveReads : mixed + 2 * expensiveOnly ≤ expensive) :
    2 * merges ≤ cheap + expensive ∧ merges ≤ expensive + bothCheap ∧
      merges ≤ cheap + bothExpensive := by omega

end Matmul4x4.Proofs.ResidualRankPorts
