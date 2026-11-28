import Matmul4x4.Proofs.Algebra

namespace Matmul4x4.Proofs.UnopenedMatching

open Algebra Pigeonhole

private theorem fold_xor_single {α : Type} [DecidableEq α] (target : α) (value : Bool) :
    ∀ (xs : List α), xs.Nodup →
      xs.foldr (fun x y => bxor (if x = target then value else false) y) false =
        if target ∈ xs then value else false := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro h
    have ht := (List.nodup_cons.mp h)
    simp only [List.foldr_cons, ih ht.2, List.mem_cons]
    by_cases hx : x = target
    · subst x
      simp [ht.1, bxor_false]
    · have hx' : target ≠ x := Ne.symm hx
      simp [hx, hx', false_bxor]

private theorem nodup_finList (n : Nat) : (finList n).Nodup := by
  induction n with
  | zero => simp [finList]
  | succ n ih =>
    simp only [finList, List.nodup_cons, List.mem_map, not_exists, not_and]
    refine ⟨?_, ?_⟩
    · intro x _ h
      exact Nat.noConfusion (congrArg Fin.val h)
    · exact List.Pairwise.map Fin.succ (fun _ _ h ne => h (Fin.ext (Nat.succ.inj (congrArg Fin.val ne)))) ih

/-- Each prescribed matching edge supplies two independent rank pivots, even
if both-ended entries in the unprescribed block can vary freely. -/
theorem matching_rank {n d : Nat} (q : QuadForm) (a b : Fin n → Fin 32)
    (hb : ∀ i j, b i = b j → i = j)
    (hab : ∀ i j, a i ≠ b j)
    (hsymm : ∀ i j, q i j = q j i)
    (hrow : ∀ i, iota q (a i) = unitVec (b i)) (hd : ImDimLe q d) :
    2 * n ≤ d := by
  obtain ⟨gs, hd, hspan⟩ := hd
  have hub : ∀ i, InSpan linXorMod gs (unitVec (b i)) := by
    intro i
    rw [← hrow]
    exact hspan _
  let corr (i : Fin n) (ls : List (Fin n)) : LinVec :=
    ls.foldr (fun j acc => vAdd (vScale (q (b i) (b j)) (unitVec (b j))) acc) vZero
  have hcorr (i : Fin n) (ls : List (Fin n)) : InSpan linXorMod gs (corr i ls) := by
    induction ls with
    | nil => exact inSpan_zero linXorMod gs
    | cons j ls ih =>
      exact inSpan_add linXorMod gs (inSpan_vScale _ _ (hub j)) ih
  have hcorr_a (i j : Fin n) (ls : List (Fin n)) : corr i ls (a j) = false := by
    induction ls with
    | nil => rfl
    | cons k ls ih =>
      have h := hab j k
      change bxor (q (b i) (b k) && (a j == b k)) (corr i ls (a j)) = false
      simp [beq_eq_false_iff_ne.mpr h, false_bxor, ih]
  have hcorr_b (i j : Fin n) : corr i (finList n) (b j) = q (b i) (b j) := by
    have he (ls : List (Fin n)) :
        corr i ls (b j) =
          ls.foldr (fun k y => bxor (if k = j then q (b i) (b j) else false) y) false := by
      induction ls with
      | nil => rfl
      | cons k ls ih =>
        change bxor (q (b i) (b k) && (b j == b k)) (corr i ls (b j)) = _
        by_cases h : k = j
        · subst k; simp [List.foldr_cons, ih]
        · have h' : b j ≠ b k := fun eq => h (hb _ _ eq.symm)
          simp [List.foldr_cons, h, beq_eq_false_iff_ne.mpr h', ih, false_bxor]
    rw [he, fold_xor_single _ _ _ (nodup_finList n)]
    simp [mem_finList]
  let u (i : Fin n) := vAdd (iota q (b i)) (corr i (finList n))
  have hu_a (i j : Fin n) : u i (a j) = (i == j) := by
    have h := congrFun (hrow j) (b i)
    change q (a j) (b i) = (b i == b j) at h
    have hei : (b i == b j) = (i == j) := by
      by_cases hij : i = j
      · subst j; simp
      · have hji := Ne.symm hij
        have hn : b i ≠ b j := fun eq => hij (hb _ _ eq)
        rw [beq_eq_false_iff_ne.mpr hn, beq_eq_false_iff_ne.mpr hij]
    change bxor (q (b i) (a j)) (corr i (finList n) (a j)) = _
    rw [hsymm, h, hei, hcorr_a, bxor_false]
  have hu_b (i j : Fin n) : u i (b j) = false := by
    change bxor (q (b i) (b j)) (corr i (finList n) (b j)) = _
    rw [hcorr_b, bxor_self]
  let point (j : Nat) : Fin 32 :=
    if h : j < n then a ⟨j, h⟩
    else if h' : j - n < n then b ⟨j - n, h'⟩ else ⟨0, by decide⟩
  let row (i : Fin (2*n)) : LinVec :=
    if h : i.val < n then u ⟨i.val, h⟩
    else unitVec (b ⟨i.val - n, by omega⟩)
  let vs := (finList (2*n)).map row
  have hlen : vs.length = 2*n := by simp [vs, length_finList]
  rw [← hlen]
  apply Nat.le_trans _ hd
  apply pivots_le_length linXorMod gs vs (fun j v => v (point j))
  · intro j; rfl
  · intro j x y; rfl
  · intro i j hi hj
    rw [hlen] at hi hj
    change nthDef vZero vs i (point j) = _
    rw [nthDef_finList_map vZero row ⟨i, hi⟩]
    change row ⟨i, hi⟩ (point j) = _
    by_cases hi' : i < n <;> by_cases hj' : j < n
    · simp only [row, point, hi', hj', dite_eq_left]
      rw [hu_a]
      by_cases h : i = j
      · subst j; simp
      · have hf : (⟨i, hi'⟩ : Fin n) ≠ ⟨j, hj'⟩ := fun eq => h (congrArg Fin.val eq)
        rw [beq_eq_false_iff_ne.mpr hf, beq_eq_false_iff_ne.mpr h]
    · have hj'' : j - n < n := by omega
      have hne : i ≠ j := by omega
      simp [row, point, hi', hj', hj'', hu_b, hne]
    · have hi'' : i - n < n := by omega
      have hne : i ≠ j := by omega
      have hba : a ⟨j, hj'⟩ ≠ b ⟨i - n, hi''⟩ := hab _ _
      simp [row, point, hi', hj', unitVec, beq_eq_false_iff_ne.mpr hba, beq_eq_false_iff_ne.mpr hne]
    · have hi'' : i - n < n := by omega
      have hj'' : j - n < n := by omega
      by_cases h : i = j
      · subst j; simp [row, point, hi', hi'', unitVec]
      · have hfn : (⟨i - n, hi''⟩ : Fin n) ≠ ⟨j - n, hj''⟩ :=
          fun eq => h (by have := congrArg Fin.val eq; dsimp at this; omega)
        have hbn : b ⟨j - n, hj''⟩ ≠ b ⟨i - n, hi''⟩ := fun eq => hfn (hb _ _ eq.symm)
        simp [row, point, hi', hj', hj'', unitVec, beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr hbn]
  · intro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    by_cases hi : i.val < n
    · simp only [row, dite_eq_left hi]
      exact inSpan_add linXorMod gs (hspan _) (hcorr _ _)
    · simp only [row, dite_eq_right hi]
      exact hub _

private theorem fold_wedge_rank (products : List (LinVec × LinVec)) :
    ImDimLe (products.foldr (fun p q => qAdd (wedge p.1 p.2) q) qZero)
      (2 * products.length) := by
  induction products with
  | nil => exact imDimLe_zero
  | cons p ps ih =>
    simp only [List.foldr_cons, List.length_cons]
    exact imDimLe_mono (by omega) (imDimLe_add (imDimLe_wedge p.1 p.2) ih)

/-- A suffix of wedges realizing (n) prescribed private matching rows uses
at least (n) wedges. The arbitrary unprescribed rows require no hypotheses. -/
theorem matching_wedge_quota {n : Nat} (products : List (LinVec × LinVec))
    (a b : Fin n → Fin 32)
    (hb : ∀ i j, b i = b j → i = j)
    (hab : ∀ i j, a i ≠ b j)
    (hrow : ∀ i, iota (products.foldr (fun p q => qAdd (wedge p.1 p.2) q) qZero) (a i) =
      unitVec (b i)) :
    n ≤ products.length := by
  have hsymm (r c : Fin 32) :
      (products.foldr (fun p q => qAdd (wedge p.1 p.2) q) qZero) r c =
      (products.foldr (fun p q => qAdd (wedge p.1 p.2) q) qZero) c r := by
    clear hrow
    induction products with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.foldr_cons, qAdd, wedge]
      rw [ih, bxor_comm (p.1 r && p.2 c) (p.1 c && p.2 r)]
  have := matching_rank _ a b hb hab hsymm hrow (fold_wedge_rank products)
  omega

def sumWedges (products : List (LinVec × LinVec)) : QuadForm :=
  products.foldr (fun p q => qAdd (wedge p.1 p.2) q) qZero

def touches {n : Nat} (a : Fin n → Fin 32) (p : LinVec × LinVec) : Bool :=
  (finList n).any fun i => p.1 (a i) || p.2 (a i)

private theorem no_touch_row {n : Nat} (a : Fin n → Fin 32)
    (p : LinVec × LinVec) (h : touches a p = false) (i : Fin n) (c : Fin 32) :
    wedge p.1 p.2 (a i) c = false := by
  have hbit : (p.1 (a i) || p.2 (a i)) = false := by
    cases hv : p.1 (a i) || p.2 (a i)
    · rfl
    · exact Bool.noConfusion (h.symm.trans (List.any_eq_true.mpr ⟨i, mem_finList i, hv⟩))
  obtain ⟨hl, hr⟩ := Bool.or_eq_false_iff.mp hbit
  simp [wedge, hl, hr, false_bxor]

private theorem sum_filter_row {n : Nat} (a : Fin n → Fin 32)
    (ps : List (LinVec × LinVec)) (i : Fin n) (c : Fin 32) :
    sumWedges (ps.filter (touches a)) (a i) c = sumWedges ps (a i) c := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases h : touches a p
    · simpa [List.filter_cons, h, sumWedges, qAdd, no_touch_row a p h i c, false_bxor]
        using ih
    · simp only [List.filter_cons, h, ite_true, sumWedges, List.foldr_cons, qAdd] at ih ⊢
      rw [ih]

/-- A prefix whose product operands miss the designated rows supplies no part
of those rows. Only suffix products touching at least one row are counted. -/
theorem unopened_matching_quota {n : Nat} (pre post : List (LinVec × LinVec))
    (a b : Fin n → Fin 32)
    (hb : ∀ i j, b i = b j → i = j)
    (hab : ∀ i j, a i ≠ b j)
    (hpre : ∀ p ∈ pre, touches a p = false)
    (hrow : ∀ i, iota (sumWedges (pre ++ post)) (a i) = unitVec (b i)) :
    n ≤ (post.filter (touches a)).length := by
  apply matching_wedge_quota _ a b hb hab
  intro i
  funext c
  change sumWedges (post.filter (touches a)) (a i) c = _
  rw [sum_filter_row]
  have hp (ls : List (LinVec × LinVec)) (hls : ∀ p ∈ ls, touches a p = false) :
      sumWedges (ls ++ post) (a i) c = sumWedges post (a i) c := by
    induction ls with
    | nil => rfl
    | cons p ps ih =>
      have hh := hls p (List.Mem.head _)
      simp only [List.cons_append, sumWedges, List.foldr_cons, qAdd,
        no_touch_row a p hh i c, false_bxor]
      exact ih (fun w hw => hls w (List.Mem.tail _ hw))
  rw [← hp pre hpre]
  exact congrFun (hrow i) c

end Matmul4x4.Proofs.UnopenedMatching
