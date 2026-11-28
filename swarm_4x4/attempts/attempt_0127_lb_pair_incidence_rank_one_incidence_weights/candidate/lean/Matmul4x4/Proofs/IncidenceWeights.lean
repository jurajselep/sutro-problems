import Std

namespace Matmul4x4.Proofs.IncidenceWeights

variable {T : Type}

inductive Vertex (T : Type) where
  | leaf (edge : T)
  | joint (left right virtual : T)

def ends : Vertex T → List T
  | .leaf t => [t]
  | .joint a b _ => [a,b]

def leafTags : Vertex T → List T
  | .leaf t => [t]
  | .joint .. => []

def virtuals : Vertex T → List T
  | .leaf _ => []
  | .joint _ _ t => [t]

def entries (v : Vertex T) : List T := ends v ++ leafTags v ++ virtuals v

def weight [DecidableEq T] (vs : List (Vertex T)) (t : T) : Nat :=
  (vs.flatMap entries).count t

def active (bit : T → Bool) : Vertex T → Bool
  | .leaf t => bit t
  | .joint a b _ => bit a || bit b

def compatible (bit : T → Bool) : Vertex T → Prop
  | .leaf _ => True
  | .joint a b x => bit x = (bit a ^^ bit b)

theorem character_count (vs : List (Vertex T)) (bit : T → Bool)
    (hbit : ∀ v ∈ vs, compatible bit v) :
    (vs.flatMap entries).countP bit = 2 * vs.countP (active bit) := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    have h := hbit v (by simp)
    have ht := ih (fun u hu => hbit u (by simp [hu]))
    simp only [List.flatMap_cons,List.countP_append,List.countP_cons, ht]
    cases v with
    | leaf t => cases hx : bit t <;> simp [entries,ends,leafTags,virtuals,active,hx] <;> omega
    | joint a b x =>
      change bit x = _ at h
      cases ha : bit a <;> cases hb : bit b <;>
        simp [entries, ends,leafTags,virtuals,active,h,ha,hb] <;> omega

/-- The edge list retains multiplicity. Every edge occurrence has two endpoints. -/
def Paired (vs : List (Vertex T)) (edges : List T) : Prop :=
  (vs.flatMap ends).Perm (edges ++ edges)

theorem lengths (vs : List (Vertex T)) :
    (vs.flatMap ends).length = vs.length + (vs.flatMap virtuals).length ∧
    (vs.flatMap entries).length = vs.length + (vs.flatMap ends).length := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    cases v <;> simp [List.flatMap_cons,entries,ends,leafTags,virtuals] at * <;> omega

theorem totals {vs : List (Vertex T)} {edges : List T} (h : Paired vs edges) :
    (vs.flatMap virtuals).length = 2*edges.length - vs.length ∧
    (vs.flatMap entries).length = vs.length + 2*edges.length := by
  have h₁ := lengths vs
  have h₂ := h.length_eq
  simp only [List.length_append] at h₂
  omega

theorem weight_formula [DecidableEq T] {vs : List (Vertex T)} {edges : List T}
    (h : Paired vs edges) (t : T) :
    weight vs t = 2*edges.count t + (vs.flatMap leafTags).count t +
      (vs.flatMap virtuals).count t := by
  have hs : weight vs t = (vs.flatMap ends).count t + (vs.flatMap leafTags).count t +
      (vs.flatMap virtuals).count t := by
    clear h
    induction vs with
    | nil => simp [weight]
    | cons v vs ih =>
      simp only [weight,List.flatMap_cons,List.count_append,entries] at *
      omega
  have hc := h.count_eq t
  simp only [List.count_append] at hc
  omega

theorem physical_weight [DecidableEq T] {vs : List (Vertex T)} {edges : List T}
    (h : Paired vs edges) {t : T} (ht : t ∈ edges) : 2 ≤ weight vs t := by
  have := List.count_pos_iff.mpr ht
  rw [weight_formula h]; omega

private theorem leaves_subset {vs : List (Vertex T)} :
    vs.flatMap leafTags ⊆ vs.flatMap ends := by
  rintro t ht
  obtain ⟨v,hv,ht⟩ := List.mem_flatMap.mp ht
  apply List.mem_flatMap.mpr
  refine ⟨v,hv,?_⟩
  cases v <;> simp_all [leafTags,ends]

theorem support_iff [DecidableEq T] {vs : List (Vertex T)} {edges : List T}
    (h : Paired vs edges) (t : T) :
    0 < weight vs t ↔ t ∈ edges ++ vs.flatMap virtuals := by
  have hleaf : t ∈ vs.flatMap leafTags → t ∈ edges := by
    intro ht
    simpa using h.mem_iff.mp (leaves_subset ht)
  rw [weight_formula h]
  rw [List.mem_append]
  simp only [←List.count_pos_iff] at hleaf ⊢
  omega

/-- Eliminate repeated tags for a list used as the candidate support. -/
def support [DecidableEq T] : List T → List T
  | [] => []
  | t::ts => if t ∈ ts then support ts else t::support ts

theorem support_mem [DecidableEq T] (t : T) (ts : List T) : t ∈ support ts ↔ t ∈ ts := by
  induction ts with
  | nil => simp [support]
  | cons a ts ih =>
    by_cases ha : a ∈ ts
    · simp only [support,ite_eq_left ha,List.mem_cons,ih]
      constructor
      · exact Or.inr
      · rintro (rfl | h) <;> assumption
    · simp [support,ha,ih]

theorem support_stats [DecidableEq T] (ts : List T) :
    (support ts).Nodup ∧ (support ts).length ≤ ts.length ∧
      ((support ts).length = ts.length ↔ ts.Nodup) := by
  induction ts with
  | nil => simp [support]
  | cons a ts ih =>
    by_cases ha : a ∈ ts
    · simp [support,ha,List.nodup_cons,ih.1]; omega
    · have hnot : a ∉ support ts := fun h => ha ((support_mem a ts).mp h)
      simp [support,ha,List.nodup_cons,hnot,ih.1,ih.2.2,ih.2.1]

theorem support_bound [DecidableEq T] {vs : List (Vertex T)} {edges : List T} (h : Paired vs edges) :
    (support (edges ++ vs.flatMap virtuals)).length ≤ edges.length + (2*edges.length - vs.length) := by
  have hl := (totals h).1
  simpa [← hl] using (support_stats (edges ++ vs.flatMap virtuals)).2.1

theorem support_equality [DecidableEq T] {vs : List (Vertex T)} {edges : List T} (h : Paired vs edges)
    (heq : (support (edges ++ vs.flatMap virtuals)).length = edges.length + (2*edges.length - vs.length)) :
    edges.Nodup ∧ (vs.flatMap virtuals).Nodup ∧
      (∀ t ∈ vs.flatMap virtuals, t ∉ edges ∧ weight vs t = 1) := by
  have hl := (totals h).1
  have hnd := (support_stats (edges ++ vs.flatMap virtuals)).2.2.mp (by simpa [← hl] using heq)
  obtain ⟨ha,hv,hd⟩ := List.nodup_append.mp hnd
  refine ⟨ha,hv,?_⟩
  intro t ht
  have hn : t ∉ edges := fun he => hd t he t ht rfl
  have hn' : t ∉ vs.flatMap leafTags := by
    intro hx
    apply hn
    simpa using h.mem_iff.mp (leaves_subset hx)
  refine ⟨hn,?_⟩
  rw [weight_formula h, List.count_eq_zero.mpr hn, List.count_eq_zero.mpr hn',
    List.nodup_iff_count_of_mem.mp hv t ht]

private theorem sum_add (us : List T) (f g : T → Int) :
    (us.map (fun t => f t + g t)).sum = (us.map f).sum + (us.map g).sum := by
  induction us with
  | nil => simp
  | cons t us ih => simp only [List.map_cons,List.sum_cons,ih]; omega

private theorem delta [DecidableEq T] (d : List T) (x : T) (v : Int) (hd : d.Nodup) :
    (d.map (fun t => if x = t then v else 0)).sum = if x ∈ d then v else 0 := by
  induction d with
  | nil => simp
  | cons t d ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    by_cases h : x=t
    · subst t; simp [ih ht,hn]
    · simp [ih ht,h]

private theorem sum_zero (us : List T) : (us.map (fun _ => (0:Int))).sum = 0 := by
  induction us with
  | nil => rfl
  | cons t us ih => simpa using ih

theorem histogram [DecidableEq T] (d xs : List T) (f : T → Int)
    (hd : d.Nodup) (hall : ∀ t, t ∈ d) :
    (d.map (fun t => (xs.count t : Int) * f t)).sum = (xs.map f).sum := by
  induction xs with
  | nil => simpa using sum_zero d
  | cons x xs ih =>
    have he : (d.map (fun t => ((x::xs).count t : Int)*f t)) =
        d.map (fun t => (xs.count t : Int)*f t + if x=t then f x else 0) := by
      apply List.map_congr_left
      intro t _
      by_cases h : x=t
      · subst t; simp [List.count_cons_self,Int.add_mul]
      · simp [h]
    rw [he,sum_add,ih,delta d x (f x) hd]
    simp [hall x,Int.add_comm]

private theorem signed_list (xs : List T) (bit : T → Bool) :
    (xs.map (fun t => if bit t = true then (-1:Int) else 1)).sum =
      (xs.length:Int) - 2*(xs.countP bit : Int) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : bit x <;> simp [h,ih] <;> omega

theorem signed_weight_sum [DecidableEq T] (domain : List T)
    (hd : domain.Nodup) (hall : ∀ t, t ∈ domain)
    {vs : List (Vertex T)} {edges : List T} (hp : Paired vs edges)
    (bit : T → Bool) (hc : ∀ v ∈ vs, compatible bit v) :
    (domain.map (fun t => (weight vs t : Int) * (if bit t = true then (-1:Int) else 1))).sum =
        (vs.length:Int) + 2*(edges.length:Int) - 4*(vs.countP (active bit):Int) := by
  unfold weight
  rw [histogram domain _ _ hd hall, signed_list, character_count vs bit hc, (totals hp).2]
  omega

end Matmul4x4.Proofs.IncidenceWeights
