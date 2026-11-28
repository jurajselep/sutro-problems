import Matmul4x4.Proofs.H1738Rows

namespace Matmul4x4.Proofs.H1738Catalogue
open Pigeonhole MatchingEndpoints H1738Physical H1738Rows

private def lastKeys {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: xs => if a ∈ xs then lastKeys xs else a :: lastKeys xs

private theorem mem_lastKeys {α : Type} [DecidableEq α] (a : α) (xs : List α) :
    a ∈ lastKeys xs ↔ a ∈ xs := by
  induction xs with
  | nil => simp [lastKeys]
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · simp only [lastKeys, h, ite_true, ih, List.mem_cons]
      exact ⟨Or.inr, fun e => e.elim (fun eq => eq ▸ h) id⟩
    · simp [lastKeys,h,ih]

private theorem nd_lastKeys {α : Type} [DecidableEq α] (xs : List α) :
    (lastKeys xs).Nodup := by
  induction xs with
  | nil => simp [lastKeys]
  | cons x xs ih =>
    by_cases h : x ∈ xs <;> simp [lastKeys,h,mem_lastKeys,ih]

private def firstKeys {α : Type} [DecidableEq α] (xs : List α) := (lastKeys xs.reverse).reverse

private theorem mem_firstKeys {α : Type} [DecidableEq α] (a : α) (xs : List α) :
    a ∈ firstKeys xs ↔ a ∈ xs := by simp [firstKeys,mem_lastKeys]

private theorem nd_firstKeys {α : Type} [DecidableEq α] (xs : List α) :
    (firstKeys xs).Nodup := by
  apply List.nodup_iff_count_of_mem.mpr
  intro a ha
  rw [firstKeys,List.count_reverse]
  exact List.nodup_iff_count_of_mem.mp (nd_lastKeys xs.reverse) a (by simpa [firstKeys] using ha)

def labels : List Label :=
  (finList 16).flatMap fun t => (finList 16).map fun l => (t,l)

private theorem labels_all (a : Label) : a ∈ labels :=
  List.mem_flatMap.mpr ⟨a.1,mem_finList _,List.mem_map.mpr ⟨a.2,mem_finList _,rfl⟩⟩

def singles : List Label := firstKeys (labels.filter fun a =>
  (a.1 != 0) && (finList 16).all fun f => !(ordinary f) || (bit f a == visible f a))

def pairs : List Pair := firstKeys (labels.flatMap fun a =>
  (labels.filter fun b => decide (a.1.val < b.1.val) && (a.1 != 0) &&
    (finList 16).all (fun f => !(ordinary f) ||
      (bxor (bit f a) (bit f b) == (visible f a || visible f b)))).map (fun b => (a,b)))

def edges : List Label := firstKeys (labels.filter fun a =>
  singles.contains a || pairs.any (fun p => p.1 == a || p.2 == a))

def lines : List Nat := firstKeys (pairs.map lineOf)

/-- Canonical ordering is lexicographic for the labels and pairs.
Lines use the order of first appearance among pairs. -/
def catalogue : Catalogue where
  singles := singles
  pairs := pairs
  edges := edges
  lines := lines
  single_nd := nd_firstKeys _
  pair_nd := nd_firstKeys _
  edge_nd := nd_firstKeys _
  line_nd := nd_firstKeys _
  single_all := by
    intro a h
    apply (mem_firstKeys _ _).2
    apply List.mem_filter.mpr
    refine ⟨labels_all a,?_⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨by simpa using h.1,?_⟩
    apply List.all_eq_true.mpr
    intro f _
    cases e : ordinary f <;> simp [e,h.2 f]
  pair_all := by
    intro p h
    apply (mem_firstKeys _ _).2
    refine List.mem_flatMap.mpr ⟨p.1,labels_all _,List.mem_map.mpr ⟨p.2,?_ , rfl⟩⟩
    apply List.mem_filter.mpr
    refine ⟨labels_all _,?_⟩
    apply Bool.and_eq_true_iff.mpr
    refine ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.1,by simpa using h.2.1⟩,?_⟩
    apply List.all_eq_true.mpr
    intro f _
    cases e : ordinary f <;> simp [e,h.2.2.2.2 f]
  edge_single := by
    intro a h
    apply (mem_firstKeys _ _).2
    exact List.mem_filter.mpr ⟨labels_all _,by simp [h]⟩
  edge_pair := by
    intro p hp
    constructor <;> apply (mem_firstKeys _ _).2 <;> apply List.mem_filter.mpr
    · refine ⟨labels_all _,Bool.or_eq_true_iff.mpr (Or.inr ?_)⟩
      exact List.any_eq_true.mpr ⟨p,hp,by simp⟩
    · refine ⟨labels_all _,Bool.or_eq_true_iff.mpr (Or.inr ?_)⟩
      exact List.any_eq_true.mpr ⟨p,hp,by simp⟩
  line_pair := by
    intro p hp
    exact (mem_firstKeys _ _).2 (List.mem_map_of_mem hp)

#print axioms catalogue
end Matmul4x4.Proofs.H1738Catalogue
