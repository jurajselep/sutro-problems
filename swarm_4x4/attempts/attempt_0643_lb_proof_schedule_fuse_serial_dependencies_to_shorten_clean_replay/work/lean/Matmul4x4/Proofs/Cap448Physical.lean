import Matmul4x4.Proofs.PhysicalCharacterBudget
import Matmul4x4.Proofs.InversePairingCharacter
import Matmul4x4.Proofs.FourMaskWords
import Matmul4x4.Proofs.ContractedEndpointBudget
import Matmul4x4.Proofs.TwoFinalCuts
import Matmul4x4.Proofs.Pigeonhole
import Matmul4x4.Proofs.Cap448FamilyProgram
import Matmul4x4.Proofs.Cap448FamilyTypes

section
namespace Matmul4x4.Proofs.AllLeafFailures
open Matmul4x4.Spec Pigeonhole Algebra CharacterRows CharacterIntersection InverseLeaf
open TaggedAdjacency PhysicalCharacterBudget

structure LeafLabel where
  partner : LinVec
  tag : Fin 16

/-- A single occurrence of a non-loop physical product at x, with a nonzero output tag. -/
def IsLeaf (rs : List Row) (x : LinVec) (l : LeafLabel) : Prop :=
  0 < l.tag.val ∧ x ≠ l.partner ∧ ∃ pre r post, rs=pre++r::post ∧ r.tag=l.tag ∧
    ((r.u=x ∧ r.v=l.partner) ∨ (r.u=l.partner ∧ r.v=x)) ∧
    ∀ s∈pre++post, s.u≠x ∧ s.v≠x

noncomputable def label (rs : List Row) (x : LinVec) : LeafLabel := by
  classical
  exact if h : ∃ l, IsLeaf rs x l then Classical.choose h else ⟨vZero,0⟩

private theorem label_spec (rs : List Row) (x : LinVec) (h : ∃ l, IsLeaf rs x l) :
    IsLeaf rs x (label rs x) := by
  classical
  simpa only [label, dite_eq_left h] using Classical.choose_spec h

private def dedup {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x::xs => if x∈xs then dedup xs else x::dedup xs

private theorem dedup_mem {α : Type} [DecidableEq α] (xs : List α) (a : α) :
    a∈dedup xs ↔ a∈xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x∈xs
    · rw [dedup,ite_eq_left hx,ih,List.mem_cons]
      exact ⟨Or.inr,fun h => h.elim (fun e => e ▸ hx) id⟩
    · simp only [dedup,ite_eq_right hx,List.mem_cons,ih]

private theorem dedup_nodup {α : Type} [DecidableEq α] (xs : List α) : (dedup xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    by_cases hx : x∈xs
    · simpa only [dedup,ite_eq_left hx] using ih
    · simpa only [dedup,ite_eq_right hx,List.nodup_cons,dedup_mem] using And.intro hx ih

variable [DecidableEq LinVec]

/-- The list includes every distinct covered physical endpoint with exactly one occurrence
and a nonzero tag; its order follows the last occurrence in the supplied cover. -/
noncomputable def leaves (rs : List Row) (ks : List LinVec) : List LinVec := by
  classical
  exact (dedup ks).filter (fun x => decide (∃ l, IsLeaf rs x l))

theorem mem_leaves (rs : List Row) (ks : List LinVec) (x : LinVec) :
    x∈leaves rs ks ↔ x∈ks ∧ ∃ l, IsLeaf rs x l := by
  classical
  simp [leaves, dedup_mem]

theorem leaves_nodup (rs : List Row) (ks : List LinVec) : (leaves rs ks).Nodup := by
  classical
  exact List.Pairwise.filter _ (dedup_nodup ks)

noncomputable def fails (rs : List Row) (f : Fin 16) (x : LinVec) :=
  let l := label rs x
  charBit f l.tag && !(pairing l.partner (applyForm (invForm f) x))

private theorem failing_leaf_data (rs : List Row) (ks : List LinVec) (f : Fin 16) (x : LinVec)
    (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks) (hx : x∈leaves rs ks) (hm : fails rs f x=true) :
    ∃ hx : x∈active rs f ks, MissedLeaf (active rs f ks) f rs (index _ x hx) := by
  have hl := label_spec rs x ((mem_leaves rs ks x).mp hx).2
  obtain ⟨_,hne,pre,r,post,hrows,htag,ori,alone⟩ := hl
  simp only [fails,Bool.and_eq_true,Bool.not_eq_true'] at hm
  have lit : charBit f r.tag=true := htag ▸ hm.1
  have hr : r∈rs := hrows ▸ List.mem_append_right _ (List.Mem.head _)
  obtain ⟨hu,hv⟩ := active_cover rs f ks hk r hr lit
  have ha : x∈active rs f ks := ori.elim (fun e => e.1 ▸ hu) (fun e => e.2 ▸ hv)
  exact ⟨ha,pre,r,post,x,(label rs x).partner,ha,hrows,rfl,hne,lit,ori,
    fun s hs _ => alone s hs, hm.2⟩

/-- A failed physical leaf is inaccessible to all 32-dimensional characters. -/
theorem fail_excess (rs : List Row) (ks : List LinVec) (f : Fin 16) (x : LinVec)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks) (hx : x∈leaves rs ks) (hm : fails rs f x=true) :
    0<f.val ∧ 33 ≤ (active rs f ks).length := by
  have hl := label_spec rs x ((mem_leaves rs ks x).mp hx).2
  obtain ⟨_,hne,pre,r,post,hrows,htag,ori,alone⟩ := hl
  have on := hm
  simp only [fails,Bool.and_eq_true,Bool.not_eq_true'] at on
  have hf : 0<f.val := by
    apply Classical.byContradiction
    intro zero
    have z : f=0 := Fin.ext (by omega)
    have dark : ∀ t : Fin 16, charBit 0 t=false := by decide
    rw [z,dark] at on
    exact Bool.noConfusion on.1
  refine ⟨hf,?_⟩
  let as := active rs f ks
  have hc := active_cover rs f ks hk
  obtain ⟨_,ab,ba⟩ := f16Mat_invertible f hf
  have size := invertible_mat4_imDim_32 ab ba as (fun i => by
    rw [← he f]; exact selected_iota f rs as hc i)
  obtain ⟨ha,_⟩ := failing_leaf_data rs ks f x hk hx hm
  have hn (s : Row) (hs : s∈rs) : (s.u=x → s.v=(label rs x).partner) ∧
      (s.v=x → s.u=(label rs x).partner) := by
    have off (ho : s∈pre++post) := alone s ho
    rw [hrows] at hs
    rcases List.mem_append.mp hs with h|h
    · obtain ⟨a,b⟩ := off (List.mem_append_left _ h)
      exact ⟨fun e => (a e).elim, fun e => (b e).elim⟩
    · rcases List.mem_cons.mp h with eq|h
      · subst s
        rcases ori with ⟨a,b⟩|⟨a,b⟩ <;> simp [a,b,hne,Ne.symm hne]
      · obtain ⟨a,b⟩ := off (List.mem_append_right _ h)
        exact ⟨fun e => (a e).elim, fun e => (b e).elim⟩
  have impossible (small : as.length=32) : False := by
    have hit := pairing_of_leaf f hf rs as x (label rs x).partner (applyForm (invForm f) x)
      ha small hc hn (he f) (by rw [he, ←form_eq]; exact apply_inverse f hf x)
    rw [on.2] at hit
    contradiction
  change 33≤as.length
  have hn32 : as.length≠32 := impossible
  have floor : 32≤as.length := size
  omega



def near (rs : List Row) (ks : List LinVec) :=
  (finList 16).filter (fun f => decide (0<f.val ∧ (active rs f ks).length=33))

def high (rs : List Row) (ks : List LinVec) :=
  (finList 16).filter (fun f => decide (0<f.val ∧ 34≤(active rs f ks).length))

noncomputable def misses (rs : List Row) (ks : List LinVec) (f : Fin 16) : Nat :=
  ((leaves rs ks).filter (fails rs f)).length

def capacity (rs : List Row) (ks : List LinVec) (f : Fin 16) : Nat :=
  let as := active rs f ks
  2 + sumList (fun i => selectedDegree as f rs i - 2) (finList as.length)

theorem physical_failure_list (rs : List Row) (ks : List LinVec) (f : Fin 16)
    (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks) :
    let as := active rs f ks
    ∃ ids : List (Fin as.length), ids.Nodup ∧ ids.length = misses rs ks f ∧
      ∀ i ∈ ids, MissedLeaf as f rs i := by
  let as := active rs f ks
  let bad := (leaves rs ks).filter (fails rs f)
  have get (x : LinVec) (hx : x∈bad) := failing_leaf_data rs ks f x hk
    (List.mem_filter.mp hx).1 (List.mem_filter.mp hx).2
  let encode := fun (a : {x // x∈bad}) => index as a.val (get a.val a.property).choose
  let ids := bad.attach.map encode
  have recover (a : {x // x∈bad}) : as.get (encode a) = a.val :=
    direction_index as a.val (get a.val a.property).choose
  have back : ids.map as.get = bad := by
    change (bad.attach.map encode).map as.get = bad
    simp only [List.map_map]
    calc
      _ = bad.attach.map (fun a => a.val) := List.map_congr_left (fun a _ => recover a)
      _ = bad := by simp
  have nd : ids.Nodup := by
    have returned : (ids.map as.get).Nodup := back ▸ List.Pairwise.filter _ (leaves_nodup rs ks)
    exact (List.pairwise_map.mp returned).imp (fun hn h => hn (congrArg as.get h))
  have missed (i) (hi : i∈ids) : MissedLeaf as f rs i := by
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
    exact (get a.val a.property).choose_spec
  exact ⟨ids, nd, by simp [ids,bad,misses], missed⟩

theorem near_cap (rs : List Row) (ks : List LinVec) (f : Fin 16)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks) (hnear : f∈near rs ks) :
    misses rs ks f ≤ capacity rs ks f := by
  have ⟨hf,len⟩ : 0<f.val ∧ (active rs f ks).length=33 := of_decide_eq_true (List.mem_filter.mp hnear).2
  obtain ⟨ids, nd, lenIds, missed⟩ := physical_failure_list rs ks f hk
  rw [← lenIds]
  exact physical_budget _ len f hf rs (he f) (active_cover rs f ks hk) ids nd missed


omit [DecidableEq LinVec] in
private theorem sum_filter {α : Type} (xs : List α) (p : α → Bool) (g : α → Nat) :
    sumList g (xs.filter p) = sumList (fun x => if p x then g x else 0) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih]

omit [DecidableEq LinVec] in
private theorem count_as_sum {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length = sumList (fun x => b2n (p x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih,Nat.add_comm]

omit [DecidableEq LinVec] in
private theorem sum_swap {α β : Type} (xs : List α) (ys : List β) (g : α → β → Nat) :
    sumList (fun x => sumList (g x) ys) xs =
      sumList (fun y => sumList (fun x => g x y) xs) ys := by
  induction xs with
  | nil => simp [sumList_const]
  | cons x xs ih => simp only [sumList_cons, sumList_add, ih]

/-- Each physical leaf has one common inverse functional across all fifteen characters.
Of the at least two failed visible characters, at most one per high character can be absorbed there. -/
theorem leaf_near_min (rs : List Row) (ks : List LinVec) (x : LinVec)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f))
    (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks) (hx : x∈leaves rs ks) :
    2-(high rs ks).length ≤ sumList (fun f => b2n (fails rs f x)) (near rs ks) := by
  have spec := label_spec rs x ((mem_leaves rs ks x).mp hx).2
  let l := label rs x
  have all := InversePairingCharacter.degree_one_failures x l.partner l.tag spec.1
  change 2 ≤ sumList (fun f => b2n (fails rs f x)) (finList 16) at all
  let isNear := fun f : Fin 16 => decide (0<f.val ∧ (active rs f ks).length=33)
  let isHigh := fun f : Fin 16 => decide (0<f.val ∧ 34≤(active rs f ks).length)
  have decomp (f) : b2n (fails rs f x) ≤ (if isNear f then b2n (fails rs f x) else 0) + b2n (isHigh f) := by
    cases h : fails rs f x with
    | false => simp
    | true =>
      obtain ⟨hf,hn⟩ := fail_excess rs ks f x he hk hx h
      by_cases n : (active rs f ks).length=33
      · simp [isNear,hf,n]
      · have large : 34≤(active rs f ks).length := by omega
        simp [isNear,isHigh,hf,n,large]
  have total := sumList_le _ _ (finList 16) (fun f _ => decomp f)
  rw [sumList_add, ←sum_filter, ←count_as_sum (finList 16) isHigh] at total
  change 2-((finList 16).filter isHigh).length ≤
    sumList (fun f => b2n (fails rs f x)) ((finList 16).filter isNear)
  omega

/-- All fifteen characters share the same failure functional for each
physical leaf, with at least two failures per nonzero tag. -/
theorem total_min (rs : List Row) (ks : List LinVec) :
    2*(leaves rs ks).length ≤ sumList (misses rs ks) (finList 16) := by
  have lower := sumList_le (fun _ => 2) (fun x => sumList (fun f =>
    b2n (fails rs f x)) (finList 16)) (leaves rs ks) (fun x hx => by
    have spec := label_spec rs x ((mem_leaves rs ks x).mp hx).2
    change 2 ≤ sumList (fun f => b2n (fails rs f x)) (finList 16)
    exact InversePairingCharacter.degree_one_failures x (label rs x).partner
      (label rs x).tag spec.1)
  rw [sumList_const, sum_swap] at lower
  change _ ≤ sumList (fun f => ((leaves rs ks).filter (fails rs f)).length) (finList 16)
  simpa only [count_as_sum] using lower

/-- The complete, deduplicated physical leaf family obeys the two-sided bound at the
same time, on the same four-bit product tagging and the same fifteen matrices. -/
theorem double_count (rs : List Row) (ks : List LinVec)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks) :
    (leaves rs ks).length * (2-(high rs ks).length) ≤ sumList (misses rs ks) (near rs ks) ∧
    sumList (misses rs ks) (near rs ks) ≤ sumList (capacity rs ks) (near rs ks) := by
  constructor
  · have lower := sumList_le _ _ (leaves rs ks) (fun x hx => leaf_near_min rs ks x he hk hx)
    rw [sumList_const,Nat.mul_comm (2-(high rs ks).length),sum_swap] at lower
    change _ ≤ sumList (fun f => ((leaves rs ks).filter (fails rs f)).length) (near rs ks)
    simpa only [count_as_sum] using lower
  · exact sumList_le _ _ (near rs ks) (fun f hf => near_cap rs ks f he hk hf)




omit [DecidableEq LinVec] in
theorem label_unique (rs : List Row) (x : LinVec) (a b : LeafLabel)
    (ha : IsLeaf rs x a) (hb : IsLeaf rs x b) : a=b := by
  obtain ⟨_,na,pre,r,post,eq,ta,oa,other⟩ := ha
  obtain ⟨_,nb,pre',s,post',eq',tb,ob,_⟩ := hb
  have incident : s.u=x ∨ s.v=x := ob.elim (fun e => Or.inl e.1) (fun e => Or.inr e.2)
  have inside : s∈rs := eq' ▸ List.mem_append_right _ (List.Mem.head _)
  have same : s=r := by
    rw [eq] at inside
    have no (h : s∈pre++post) := incident.elim (other s h).1 (other s h).2
    rcases List.mem_append.mp inside with h|h
    · exact (no (List.mem_append_left _ h)).elim
    · rcases List.mem_cons.mp h with h|h
      · exact h
      · exact (no (List.mem_append_right _ h)).elim
  subst s
  have partner : a.partner=b.partner := by
    rcases oa with ⟨u,v⟩|⟨u,v⟩ <;> rcases ob with ⟨u',v'⟩|⟨u',v'⟩ <;>
      first | exact v.symm.trans v' | exact u.symm.trans u' | exact (nb (u.symm.trans u')).elim |
        exact (nb (v.symm.trans v')).elim
  cases a; cases b; simp_all

omit [DecidableEq LinVec] in
theorem label_eq (rs : List Row) (x : LinVec) (l : LeafLabel) (h : IsLeaf rs x l) :
    label rs x=l := label_unique rs x _ l (label_spec rs x ⟨l,h⟩) h

/-- Failures of a fixed four-bit functional outside an arbitrary high-character set. -/
def outsideCount (H : List (Fin 16)) (t l : Fin 16) : Nat :=
  sumList (fun f => if f∈H then 0 else b2n (InversePairingCharacter.failed t l f)) (finList 16)

/-- Exact finite minimum over all sixteen possibilities for the physical inverse functional. -/
def minOutside (H : List (Fin 16)) (t : Fin 16) : Nat :=
  (finList 16).foldr (fun l acc => min (outsideCount H t l) acc) 16

omit [DecidableEq LinVec] in
theorem minOutside_le (H : List (Fin 16)) (t l : Fin 16) :
    minOutside H t ≤ outsideCount H t l := by
  have bound (ls : List (Fin 16)) (hl : l∈ls) :
      ls.foldr (fun m acc => min (outsideCount H t m) acc) 16 ≤ outsideCount H t l := by
    induction ls with
    | nil => contradiction
    | cons m ms ih =>
      rcases List.mem_cons.mp hl with rfl|hm
      · exact Nat.min_le_left _ _
      · exact Nat.le_trans (Nat.min_le_right _ _) (ih hm)
  exact bound _ (mem_finList l)

/-- The measured failures outside H are exactly the near-character failures of the same
one program, even though the computable table searches over four-bit functionals only. -/
theorem near_exact (rs : List Row) (ks : List LinVec) (x : LinVec)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f))
    (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks) (hx : x∈leaves rs ks) :
    sumList (fun f => b2n (fails rs f x)) (near rs ks) =
      outsideCount (high rs ks) (label rs x).tag
        (InversePairingCharacter.functional x (label rs x).partner) := by
  unfold near outsideCount
  rw [sum_filter]
  congr 1
  funext f
  have failure (f) : InversePairingCharacter.failed (label rs x).tag
      (InversePairingCharacter.functional x (label rs x).partner) f = fails rs f x := by
    simp only [InversePairingCharacter.failed, fails, InversePairingCharacter.pairing_as_character]
  simp only [failure]
  cases h : fails rs f x with
  | false => simp
  | true =>
    obtain ⟨hf,hn⟩ := fail_excess rs ks f x he hk hx h
    by_cases n : (active rs f ks).length=33
    · simp [high,List.mem_filter,mem_finList,hf,n]
    · have hl : 34≤(active rs f ks).length := by omega
      simp [high,List.mem_filter,mem_finList,hf,n,hl]

/-- A stronger source-level bound uses the exact tag multiplicities and the high masks.
For example, a tag admitting no compatible inverse functional outside H contributes
at least one near failure even if H has two or more characters. -/
theorem mask_budget (rs : List Row) (ks : List LinVec)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks) :
    sumList (fun x => minOutside (high rs ks) (label rs x).tag) (leaves rs ks)
        ≤ sumList (misses rs ks) (near rs ks) := by
  have lo := sumList_le (fun x => minOutside (high rs ks) (label rs x).tag)
    (fun x => sumList (fun f => b2n (fails rs f x)) (near rs ks)) (leaves rs ks)
    (fun x hx => (near_exact rs ks x he hk hx).symm ▸ minOutside_le _ _ _)
  rw [sum_swap] at lo
  change _ ≤ sumList (fun f => ((leaves rs ks).filter (fails rs f)).length) (near rs ks)
  simpa only [count_as_sum] using lo



omit [DecidableEq LinVec] in
theorem compatible_iff (H : List (Fin 16)) (t : Fin 16) :
    minOutside H t=0 ↔ ∃ l : Fin 16, outsideCount H t l=0 := by
  constructor
  · have find (ls : List (Fin 16)) (h : ls.foldr (fun m acc => min (outsideCount H t m) acc) 16=0) :
        ∃ l, outsideCount H t l=0 := by
      induction ls with
      | nil => contradiction
      | cons m ms ih =>
        by_cases hz : outsideCount H t m=0
        · exact ⟨m,hz⟩
        · apply ih
          change min (outsideCount H t m) _ = 0 at h
          omega
    exact find _
  · rintro ⟨l,hl⟩
    have le := minOutside_le H t l
    omega

def compatibleTags (H : List (Fin 16)) :=
  (finList 16).filter (fun t => decide (0<t.val ∧ minOutside H t=0))

theorem incompatible_leaf_count (rs : List Row) (ks : List LinVec)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks) :
    ((leaves rs ks).filter (fun x => decide ((label rs x).tag∉compatibleTags (high rs ks)))).length
      ≤ sumList (misses rs ks) (near rs ks) := by
  rw [count_as_sum]
  apply Nat.le_trans _ (mask_budget rs ks he hk)
  apply sumList_le
  intro x hx
  have pos := (label_spec rs x ((mem_leaves rs ks x).mp hx).2).1
  by_cases hz : minOutside (high rs ks) (label rs x).tag=0
  · simp [compatibleTags,mem_finList,pos,hz]
  · simp [compatibleTags,mem_finList,pos,hz]
    omega



/-- Raw endpoint multiplicity on all products, with both ends of a loop counted. -/
def degree (rs : List Row) (x : LinVec) :=
  sumList (fun r => (if r.u=x then 1 else 0) + (if r.v=x then 1 else 0)) rs

private theorem degree_zero (rs : List Row) (x : LinVec) :
    degree rs x=0 ↔ ∀ r∈rs, r.u≠x ∧ r.v≠x := by
  induction rs with
  | nil => simp [degree]
  | cons r rs ih =>
    change (if r.u=x then 1 else 0) + (if r.v=x then 1 else 0) + degree rs x=0 ↔ _
    by_cases hu : r.u=x <;> by_cases hv : r.v=x <;> simp [hu,hv,ih]

private theorem split_degree (pre : List Row) (r : Row) (post : List Row) (x : LinVec) :
    degree (pre++r::post) x =
      (if r.u=x then 1 else 0) + (if r.v=x then 1 else 0) + degree (pre++post) x := by
  simp only [degree,sumList_append,sumList_cons]
  omega

/-- Membership in the canonical list is equivalent to the raw test used by the native
degree profiler: one physical incidence and a nonzero tag on that incident row. -/
theorem operational_leaf (rs : List Row) (ks : List LinVec) (x : LinVec) :
    x∈leaves rs ks ↔ x∈ks ∧ degree rs x=1 ∧
      ∃ r∈rs, 0<r.tag.val ∧ (r.u=x ∨ r.v=x) := by
  rw [mem_leaves]
  constructor
  · rintro ⟨hx,l,pos,hne,pre,r,post,e,t,ori,alone⟩
    have zero := (degree_zero _ _).2 alone
    have d : degree rs x=1 := by
      rw [e,split_degree,zero]
      rcases ori with ⟨hu,hv⟩|⟨hu,hv⟩ <;> simp [hu,hv,Ne.symm hne]
    exact ⟨hx,d,r,e ▸ List.mem_append_right _ (List.Mem.head _),t ▸ pos,
      ori.elim (fun b => Or.inl b.1) (fun b => Or.inr b.2)⟩
  · rintro ⟨hx,hd,r,hr,pos,inc⟩
    obtain ⟨pre,post,e⟩ := List.append_of_mem hr
    rw [e,split_degree] at hd
    have alone : ∀ s∈pre++post, s.u≠x ∧ s.v≠x := by
      apply (degree_zero _ _).mp
      rcases inc with h|h <;> simp [h] at hd <;> omega
    refine ⟨hx,?_⟩
    rcases inc with hu|hv
    · have hn : r.v≠x := by intro hv; simp [hu,hv] at hd; omega
      exact ⟨⟨r.v,r.tag⟩,pos,Ne.symm hn,pre,r,post,e,rfl,Or.inl ⟨hu,rfl⟩,alone⟩
    · have hn : r.u≠x := by intro hu; simp [hu,hv] at hd; omega
      exact ⟨⟨r.u,r.tag⟩,pos,Ne.symm hn,pre,r,post,e,rfl,Or.inr ⟨rfl,hv⟩,alone⟩

end Matmul4x4.Proofs.AllLeafFailures
end

section
namespace Matmul4x4.Proofs.MajorLeafTables
abbrev F := Fin 16
abbrev Nibble := Fin 4

/-- Four characters per block. Each of the 256 bits records the compatibility
of one pair (tag, inverse functional) with that block of major characters. -/
private def blocks : Array Nat := #[
  300813706630197741065117661924792783294461764399231451840670966805453930495,
  300813706630197741065117661924792783294461764399231451840670966805453930495,
  38747405843061367236124688379615285595539732731790058970432217164307899416575,
  38747405843061367236124688379615285595539732731790058970432217164307899416575,
  77194895732009499885003823845018745159835844567470456965432457551444707966975,
  77194895732009499885003823845018745159835844567470456965432457551444707966975,
  115791669868946832048086116232833236080486921729910423573350763845204630634495,
  115791669868946832048086116232833236080486921729910423573350763845204630634495,
  300955250616170846779274001155611957084513090858679441111645352150098968575,
  300955250616170846779274001155611957084513090858679441111645352150098968575,
  38747547389180325624266458051105112936074130931328509305149103054197878685695,
  38747547389180325624266458051105112936074130931328509305149103054197878685695,
  77195315098245877978061079288614408765874560630121595086093366209607872741375,
  77195315098245877978061079288614408765874560630121595086093366209607872741375,
  115792089237316195423570985008687907853269984665640564039457584007913129639935,
  115792089237316195423570985008687907853269984665640564039457584007913129639935,
  16326558997096114494309420433947763005991277360626296828996994097888861945855,
  27245840471846881278630874276037007423221875304928521268274116922711659053055,
  16326808107003325494567839991312138672361752031560628002443186284953509625855,
  27246548574846100518531798039333239598804569997106113000317147428826554105855,
  16326559000601039201633478659104562455274185124202450971712564362800347283455,
  27245840482947879455060559497587672139927152609099698197248436518024764522495,
  16326808110508301676480903566762943924039177701907041290697791454098996658175,
  27246548585947150169550488611177910117904365208047549074830501928373661270015,
  74791528370613057660844652184567202477799806631381579846814356934504716107775,
  115791381123215817656321745976804634627081716774007772488487557036339337035775,
  74791777480520268661103071742311248331175265161300556623852387476209796120575,
  115792089226215040913567780387956225844574626178076516141435826561250865709055,
  74791528374117984376841290147846697967268578413966117673694470955594861182975,
  115791381134316817841424010936477995383972858097187333101626420387831102242815,
  74791777484025246851688715055884749623038554850655353596271536401533942890495,
  115792089237316195423570985008687907853269984665640564039457584007913129639935,
  32598828830618181511641105308827933946700221270205849668995664913651905134591,
  40868586066086322824926811784081609648228212062097766664974126881652550991871,
  32599057073526665709391247099037414525138995350966159656772663017422160855039,
  40868939430107292482672335924717759195642142421992348637471290581111900143615,
  32598828840730732612693409616817134237592183749842886945565431384236830031871,
  40868586091367546361722137574081596097343464822418594411313844376527228698623,
  32599057083639216822997754877799976344446919931548658258859617531119886073855,
  40868939455388541743030573329335517238363409650024224410558488684307337117695,
  47758376646416719863756620728486645527331885949299003833853294438689285144575,
  115791735848013717556189333556692435707645225656785079272096649982206056136703,
  47758604889325205668444806777686401734845038302992415890333337497816277188607,
  115792089212034689021740157488692645337767831573728119459400220297687828791295,
  47758376656529270989917331978022568874928138835032138025524570812328681734143,
  115791735873295146806162731438994425734985187757326697543380217901798877102079,
  47758604899437808229177137785684506741237358023202184809982387044984391991295,
  115792089237316195423570985008687907853269984665640564039457584007913129639935,
  43592354785615032188551922258134046624263868803013746819847525334445969178623,
  43592354785615032193554059609789839711579326291603381944599717292994113634303,
  46316832961082985199797725944719674683253753580972007266799183425464472502271,
  46316832961082985204799867790493002911544828516560089330869562867762063278079,
  108980886926124538414030073683374990581149198223087979675391616560864709115903,
  108980886926124538419032211035807596676337672172920410360131651405288549974015,
  115792082362424894379602044489178989254360339186279793423825466832496481075199,
  115792082362424894384604186335729131187422718037192644258653817043888227024895,
  43592357535628322511375992994844923755942838180396811280687858840662812196863,
  43592357535628322516383015176037226874883613448745304123590173833650995527679,
  46316835711102446164711751204088632950728442490432510841062928262190784839679,
  46316835711102446169718777879398471211325399939621327550247073441939370016767,
  108980893801009668810902033004139176070387803632834264110612672669292203933695,
  108980893801009668815909055186108292202646113233160567929211972172243727876095,
  115792089237316195418563958332601255882116923063471024680324505083477267316735,
  115792089237316195423570985008687907853269984665640564039457584007913129639935]

def cell (k : Nibble) (b : F) := blocks[16*k.val+b.val]?.getD 0

def point (k j : Nibble) : F := ⟨4*k.val+j.val, by have := k.isLt; have := j.isLt; omega⟩

def seen (t : F) : Nat := (#[0,43690,52428,26214,61680,23130,15420,38550,65280,21930,13260,39270,4080,42330,49980,27030] : Array Nat)[t.val]?.getD 0

def pop4 (n : Nat) := (#[0,1,1,2,1,2,2,3,1,2,2,3,2,3,3,4] : Array Nat)[n%16]?.getD 0

def pop (word : Nat) : Nat :=
  pop4 word + pop4 (word>>>4) + pop4 (word>>>8) + pop4 (word>>>12)

end Matmul4x4.Proofs.MajorLeafTables

namespace Matmul4x4.Proofs.MajorLeafCatalogue
open MajorLeafTables
abbrev F := Fin 16
set_option maxRecDepth 8192
set_option maxHeartbeats 100000000

/-- Four nibbles, with bit f indicating that character f is major. -/
structure Major where
  q0 : F
  q1 : F
  q2 : F
  q3 : F

def block (m : Major) (k : Nibble) : F := #[m.q0,m.q1,m.q2,m.q3][k.val]?.getD 0

def has (m : Major) (f : F) : Bool :=
  (block m ⟨f.val/4, by have := f.isLt; omega⟩).val.testBit (f.val%4)

def size (m : Major) := pop4 m.q0.val + pop4 m.q1.val + pop4 m.q2.val + pop4 m.q3.val

def allowed (m : Major) : Nat :=
  cell 0 m.q0 &&& cell 1 m.q1 &&& cell 2 m.q2 &&& cell 3 m.q3

def word (pred : Nat → Bool) (i : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (pred i).toNat + 2*word pred (i+1) n

def hasMatch (allow : Nat) (t : Nat) := t != 0 && (allow >>> (16*t))%65536 != 0

def tags (m : Major) := word (hasMatch (allowed m)) 0 16

def points : List F := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
def orthogonal (ts : Nat) := word (fun i => i != 0 && (ts &&& seen (Fin.ofNat 16 i)) == 0) 0 16
def weighted (ts : Nat) := word (fun i => pop (ts &&& seen (Fin.ofNat 16 i)) == 2) 0 16

end Matmul4x4.Proofs.MajorLeafCatalogue
end

section
namespace Matmul4x4.Proofs.MajorLeafTables
def wordFailure (t l f : F) :=
  (FourMaskSound.vmask t).testBit f.val && !(FourMaskSound.dmask l).testBit f.val
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cell_word : ∀ (k : Nibble) (b t l : F),
    (cell k b).testBit (16*t.val+l.val) = decide (∀ j : Nibble,
      wordFailure t l (point k j) = true → b.val.testBit j.val = true) := by decide +kernel
end Matmul4x4.Proofs.MajorLeafTables
end

section
namespace Matmul4x4.Proofs.MajorLeafTables
open CharacterRows InversePairingCharacter
set_option maxRecDepth 8192
set_option maxHeartbeats 100000000

private theorem vtable : ∀ t f : F, (FourMaskSound.vmask t).testBit f.val = charBit f t := by decide
private theorem dtable : ∀ l f : F, (FourMaskSound.dmask l).testBit f.val = charBit l (inverseCode f) := by decide

theorem cell_spec : ∀ (k : Nibble) (b t l : F),
    (cell k b).testBit (16*t.val+l.val) = decide (∀ j : Nibble,
      failed t l (point k j) = true → b.val.testBit j.val = true) := by
  intro k b t l
  rw [cell_word, decide_eq_decide]
  simp only [wordFailure, vtable, dtable, failed]

/-- The bit at f is its pairing with this tag. -/
theorem seen_spec : ∀ (t f : F), (seen t).testBit f.val = charBit f t := by decide

end Matmul4x4.Proofs.MajorLeafTables
end

section
namespace Matmul4x4.Proofs.MajorLeafCatalogue
open MajorLeafTables CharacterRows InversePairingCharacter Pigeonhole
set_option maxRecDepth 8192
set_option maxHeartbeats 100000000

private theorem has_point (m : Major) (k j : Nibble) :
    has m (point k j) = (block m k).val.testBit j.val := by
  have v := j.isLt
  have h1 : (4*k.val + j.val) / 4 = k.val := by omega
  have h2 : (4*k.val + j.val) % 4 = j.val := by omega
  simp [has,point,h1,h2]

/-- Bit 16t+l is present exactly when all failures of this particular tag and
inverse functional lie in the major set. -/
theorem allowed_iff (m : Major) (t l : F) :
    (allowed m).testBit (16*t.val+l.val) = true ↔
      ∀ f : F, failed t l f = true → has m f = true := by
  have b : ∀ k : Nibble, ((cell k (block m k)).testBit (16*t.val+l.val) = true) ↔
      ∀ j : Nibble, failed t l (point k j) = true → has m (point k j) = true := by
    intro k
    simp only [cell_spec, decide_eq_true_eq, has_point]
  have z : ∀ k : Nibble, k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by decide
  simp only [allowed, Nat.testBit_and, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩ f
    let k : Nibble := ⟨f.val/4, by have := f.isLt; omega⟩
    let j : Nibble := ⟨f.val%4, by omega⟩
    have hf : point k j = f := by apply Fin.ext; dsimp [point,k,j]; omega
    rw [←hf]
    apply (b k).mp _ j
    rcases z k with h|h|h|h <;> rw [h] <;> assumption
  · intro h
    exact ⟨⟨⟨(b 0).mpr (fun j => h _),(b 1).mpr (fun j => h _)⟩,(b 2).mpr (fun j => h _)⟩,(b 3).mpr (fun j => h _)⟩

private theorem word_bit (pred : Nat → Bool) (i n j : Nat) (hj : j<n) :
    (word pred i n).testBit j = pred (i+j) := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => cases h : pred i <;> simp [word,h,Nat.testBit_zero]
    | succ j =>
      rw [Nat.testBit_succ]
      have b : (pred i).toNat ≤ 1 := by cases pred i <;> decide
      have q : (word pred i (n+1))/2 = word pred (i+1) n := by change ((pred i).toNat + 2 * word pred (i+1) n)/2 = _; omega
      rw [q,ih _ _ (by omega)]
      congr 1; omega

theorem eligible_iff (m : Major) (t : F) :
    (tags m).testBit t.val = true ↔ 0<t.val ∧ ∃ l : F, ∀ f : F, failed t l f = true → has m f = true := by
  rw [tags,word_bit _ _ _ _ t.isLt,Nat.zero_add]
  simp only [hasMatch, Bool.and_eq_true, bne_iff_ne]
  let n := ((allowed m) >>> (16*t.val))%65536
  have hb (l : F) : n.testBit l.val = (allowed m).testBit (16*t.val+l.val) := by
    change (((allowed m) >>> (16*t.val))%2^16).testBit l.val = _
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]; simp [l.isLt]
  constructor
  · rintro ⟨ht,hn⟩
    have hsmall : n < 2^16 := Nat.mod_lt _ (by decide)
    have j : ∃ l : F, n.testBit l.val = true := by
      have nonzero : n ≠ 0 := hn
      have high : n.log2 < 16 := (Nat.log2_lt (by omega : n≠0)).mpr hsmall
      exact ⟨⟨n.log2,high⟩,Nat.testBit_log2 nonzero⟩
    obtain ⟨l,hl⟩ := j
    exact ⟨by omega,l,(allowed_iff m t l).mp ((hb l) ▸ hl)⟩
  · rintro ⟨ht,l,hl⟩
    have h := (hb l).trans ((allowed_iff m t l).mpr hl)
    exact ⟨by omega,fun hz => by change n=0 at hz; simp [hz] at h⟩

theorem all_points : ∀ f : F, f ∈ points := by decide


theorem weighted_nonzero (ts : Nat) (f : F) (hf : (weighted ts).testBit f.val = true) : 0<f.val := by
  by_cases z : f.val=0
  · have eq : f=0 := Fin.ext z
    subst f
    rw [weighted,word_bit _ _ _ _ (show (0:F).val < 16 by decide)] at hf
    have no : seen 0 = 0 := by decide
    change (pop (ts &&& seen 0) == 2) = true at hf
    simp [no,show pop 0=0 by decide] at hf
  · omega

private theorem symmetric : ∀ f t : F, charBit t f = charBit f t := by decide

/-- Every nonzero character selected by this word annihilates every eligible tag. -/
theorem orthogonal_spec (ts : Nat) (f : F) (hf : (orthogonal ts).testBit f.val = true) :
    0<f.val ∧ ∀ t : F, ts.testBit t.val = true → charBit f t = false := by
  rw [orthogonal,word_bit _ _ _ _ f.isLt,Nat.zero_add] at hf
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, Fin.ofNat_val_eq_self] at hf
  refine ⟨by omega,?_⟩
  intro t ht
  have h := congrArg (fun x : Nat => x.testBit t.val) hf.2
  simpa [Nat.testBit_and,ht,seen_spec,symmetric f t] using h


private def nibbleOf (a b c d : Bool) : F :=
  ⟨a.toNat+2*b.toNat+4*c.toNat+8*d.toNat,by cases a <;> cases b <;> cases c <;> cases d <;> decide⟩
private theorem nibble_bit : ∀ (a b c d : Bool) (j : Nibble),
    (nibbleOf a b c d).val.testBit j.val = (#[a,b,c,d][j.val]?.getD false) := by decide
private theorem nibble_count : ∀ a b c d : Bool, pop4 (nibbleOf a b c d).val =
    a.toNat+b.toNat+c.toNat+d.toNat := by decide

def ofPredicate (p : F → Bool) : Major :=
  ⟨nibbleOf (p 0) (p 1) (p 2) (p 3),nibbleOf (p 4) (p 5) (p 6) (p 7),
   nibbleOf (p 8) (p 9) (p 10) (p 11),nibbleOf (p 12) (p 13) (p 14) (p 15)⟩

theorem size_ofPredicate (p : F → Bool) : size (ofPredicate p) = sumList (fun f => (p f).toNat) points := by
  simp only [size,ofPredicate,nibble_count,points,sumList_cons,sumList_nil]
  omega

theorem has_ofPredicate (p : F → Bool) (f : F) : has (ofPredicate p) f = p f := by
  have all : ∀ x : F, x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 ∨ x=7 ∨ x=8 ∨ x=9 ∨ x=10 ∨ x=11 ∨ x=12 ∨ x=13 ∨ x=14 ∨ x=15 := by decide
  rcases all f with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst f <;>
    first | exact nibble_bit _ _ _ _ 0 | exact nibble_bit _ _ _ _ 1 | exact nibble_bit _ _ _ _ 2 | exact nibble_bit _ _ _ _ 3

end Matmul4x4.Proofs.MajorLeafCatalogue
end

section
namespace Matmul4x4.Proofs.MajorLeafWeights
open MajorLeafTables MajorLeafCatalogue CharacterRows Pigeonhole
abbrev F := Fin 16
set_option maxRecDepth 8192

private theorem nib : ∀ k : F, pop4 k.val = (k.val.testBit 0).toNat +
    (k.val.testBit 1).toNat + (k.val.testBit 2).toNat + (k.val.testBit 3).toNat := by decide
private theorem nib_spec (n : Nat) : pop4 n = (n.testBit 0).toNat +
    (n.testBit 1).toNat + (n.testBit 2).toNat + (n.testBit 3).toNat := by
  exact (show pop4 n = pop4 (n % 16) by simp [pop4]).trans (by
    have hs := nib ⟨n % 16,Nat.mod_lt _ (by decide)⟩
    change pop4 (n%16) = _ at hs
    simp only [show (16:Nat)=2^4 by decide,Nat.testBit_mod_two_pow] at hs
    exact hs)

/-- Population count equals a sum over the actual sixteen binary characters. -/
theorem pop_spec (n : Nat) : pop n = sumList (fun f : F => (n.testBit f.val).toNat) points := by
  simp only [pop,nib_spec,Nat.testBit_shiftRight,points,sumList_cons,sumList_nil,Fin.isValue]
  change ((n.testBit 0).toNat + (n.testBit 1).toNat + (n.testBit 2).toNat + (n.testBit 3).toNat) + ((n.testBit 4).toNat + (n.testBit 5).toNat + (n.testBit 6).toNat + (n.testBit 7).toNat) + ((n.testBit 8).toNat + (n.testBit 9).toNat + (n.testBit 10).toNat + (n.testBit 11).toNat) + ((n.testBit 12).toNat + (n.testBit 13).toNat + (n.testBit 14).toNat + (n.testBit 15).toNat) = (n.testBit 0).toNat + ((n.testBit 1).toNat + ((n.testBit 2).toNat + ((n.testBit 3).toNat + ((n.testBit 4).toNat + ((n.testBit 5).toNat + ((n.testBit 6).toNat + ((n.testBit 7).toNat + ((n.testBit 8).toNat + ((n.testBit 9).toNat + ((n.testBit 10).toNat + ((n.testBit 11).toNat + ((n.testBit 12).toNat + ((n.testBit 13).toNat + ((n.testBit 14).toNat + ((n.testBit 15).toNat + (0))))))))))))))))
  omega

private theorem swap {α β} (xs : List α) (ys : List β) (g : α → β → Nat) :
    sumList (fun y => sumList (fun x => g x y) xs) ys = sumList (fun x => sumList (g x) ys) xs := by
  induction xs with
  | nil => simp [sumList_const]
  | cons x xs ih => simp only [sumList_cons, sumList_add, ih]

def leafAt (f : F) (t : F) := (charBit f t).toNat
def pairAt (f : F) (tu : F × F) := (charBit f tu.1 || charBit f tu.2).toNat

private theorem mul_sum {α} (k : Nat) (a : List α) (g : α → Nat) :
    k * sumList g a = sumList (fun x => k*g x) a := by
  induction a with
  | nil => simp
  | cons x xs ih => simp [Nat.mul_add,ih]

private theorem bool_product (a b : Bool) : (a && b).toNat = a.toNat*b.toNat := by cases a <;> cases b <;> decide

/-- The weighted rank demand can be added over a shared list of degree-one
and degree-two vertices, including repeated and zero tags. -/
theorem weighted_count (cut : Nat) (leaves : List F) (pairs : List (F×F))
    (rank : ∀ f : F, cut.testBit f.val = true →
      32 ≤ sumList (leafAt f) leaves + sumList (pairAt f) pairs)
    (leaf : ∀ t ∈ leaves, pop (cut &&& seen t) ≤ 4)
    (pair : ∀ t u : F, pop (cut &&& (seen t ||| seen u)) ≤ 9) :
    32*pop cut ≤ 4*leaves.length + 9*pairs.length := by
  have lc (t : F) : sumList (fun f : F => (cut.testBit f.val).toNat*leafAt f t) points =
      pop (cut &&& seen t) := by simp only [pop_spec,Nat.testBit_and,seen_spec,bool_product,leafAt]
  have pc (tu : F×F) : sumList (fun f : F => (cut.testBit f.val).toNat*pairAt f tu) points =
      pop (cut &&& (seen tu.1 ||| seen tu.2)) := by
    simp only [pop_spec,Nat.testBit_and,Nat.testBit_or,seen_spec,bool_product,pairAt]
  rw [pop_spec,mul_sum]
  have ineq := sumList_le (fun f : F => 32*(cut.testBit f.val).toNat)
    (fun f : F => (cut.testBit f.val).toNat*(sumList (leafAt f) leaves + sumList (pairAt f) pairs)) points (by
      intro f _
      cases h : cut.testBit f.val <;> simp [h,rank f])
  simp only [Nat.mul_add,mul_sum,sumList_add] at ineq
  rw [swap leaves points,swap pairs points] at ineq
  simp only [lc,pc] at ineq
  have l := sumList_le _ (fun _ => 4) leaves leaf
  have p := sumList_le (fun tu : F×F => pop (cut &&& (seen tu.1 ||| seen tu.2))) (fun _ => 9) pairs (fun tu _ => pair tu.1 tu.2)
  rw [sumList_const] at l p
  omega

end Matmul4x4.Proofs.MajorLeafWeights
end

section
namespace Matmul4x4.Proofs.MajorLeafCensus
open MajorLeafTables MajorLeafCatalogue
abbrev F := Fin 16
set_option maxRecDepth 20000
set_option maxHeartbeats 200000000

/-- The finite statement includes the annihilator multiplicity bound for an
arbitrary tag and the two weighted cut maxima in the full-span case. -/
def census (m : Major) : Bool :=
  if m.q0.val%2 != 0 || size m > 4 then true else
  let ts := tags m
  let an := orthogonal ts
  let a := pop an
  let h := size m
  let values := match h with
    | 0 | 1 => a == 15
    | 2 => a == 7 || a == 15
    | 3 => a == 1 || a == 7 || a == 15
    | _ => a == 0 || a == 1 || a == 3 || a == 7
  values && (if a == 0 then
    let cut := weighted ts
    h == 4 && pop ts == 5 && pop cut == 10 &&
    points.all (fun t => !(ts.testBit t.val) || pop (cut &&& seen t) ≤ 4) &&
    points.all (fun t => points.all (fun u => pop (cut &&& (seen t ||| seen u)) ≤ 9))
  else points.all (fun t => 2*pop (an &&& seen t) ≤ a+1))

theorem all16 (p : F → Prop) (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4) (h5 : p 5) (h6 : p 6) (h7 : p 7) (h8 : p 8) (h9 : p 9) (h10 : p 10) (h11 : p 11) (h12 : p 12) (h13 : p 13) (h14 : p 14) (h15 : p 15) : ∀ x, p x := by
  have vals : ∀ x : F, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 := by decide
  intro x
  rcases vals x with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> subst x <;> assumption

end Matmul4x4.Proofs.MajorLeafCensus
end

section
namespace Matmul4x4.Proofs.MajorLeafCensus
open MajorLeafTables MajorLeafCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 200000000

private theorem page8_0 : ∀ c d : F, census ⟨8,0,c,d⟩ = true := by decide +kernel
private theorem page8_1 : ∀ c d : F, census ⟨8,1,c,d⟩ = true := by decide +kernel
private theorem page8_2 : ∀ c d : F, census ⟨8,2,c,d⟩ = true := by decide +kernel
private theorem page8_3 : ∀ c d : F, census ⟨8,3,c,d⟩ = true := by decide +kernel
private theorem page8_4 : ∀ c d : F, census ⟨8,4,c,d⟩ = true := by decide +kernel
private theorem page8_5 : ∀ c d : F, census ⟨8,5,c,d⟩ = true := by decide +kernel
private theorem page8_6 : ∀ c d : F, census ⟨8,6,c,d⟩ = true := by decide +kernel
private theorem page8_7 : ∀ c d : F, census ⟨8,7,c,d⟩ = true := by decide +kernel
private theorem page8_8 : ∀ c d : F, census ⟨8,8,c,d⟩ = true := by decide +kernel
private theorem page8_9 : ∀ c d : F, census ⟨8,9,c,d⟩ = true := by decide +kernel
private theorem page8_10 : ∀ c d : F, census ⟨8,10,c,d⟩ = true := by decide +kernel
private theorem page8_11 : ∀ c d : F, census ⟨8,11,c,d⟩ = true := by decide +kernel
private theorem page8_12 : ∀ c d : F, census ⟨8,12,c,d⟩ = true := by decide +kernel
private theorem page8_13 : ∀ c d : F, census ⟨8,13,c,d⟩ = true := by decide +kernel
private theorem page8_14 : ∀ c d : F, census ⟨8,14,c,d⟩ = true := by decide +kernel
private theorem page8_15 : ∀ c d : F, census ⟨8,15,c,d⟩ = true := by decide +kernel
theorem page8 : ∀ b c d : F, census ⟨8,b,c,d⟩ = true := all16 _ page8_0 page8_1 page8_2 page8_3 page8_4 page8_5 page8_6 page8_7 page8_8 page8_9 page8_10 page8_11 page8_12 page8_13 page8_14 page8_15

theorem page9 : ∀ b c d : F, census ⟨9,b,c,d⟩ = true := by
  intro b c d
  have odd : ((9 : F).val % 2 != 0) = true := by decide
  simp [census,odd]
end Matmul4x4.Proofs.MajorLeafCensus
end

section
namespace Matmul4x4.Proofs.MajorLeafCensus
open MajorLeafTables MajorLeafCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 200000000

private theorem page6_0 : ∀ c d : F, census ⟨6,0,c,d⟩ = true := by decide +kernel
private theorem page6_1 : ∀ c d : F, census ⟨6,1,c,d⟩ = true := by decide +kernel
private theorem page6_2 : ∀ c d : F, census ⟨6,2,c,d⟩ = true := by decide +kernel
private theorem page6_3 : ∀ c d : F, census ⟨6,3,c,d⟩ = true := by decide +kernel
private theorem page6_4 : ∀ c d : F, census ⟨6,4,c,d⟩ = true := by decide +kernel
private theorem page6_5 : ∀ c d : F, census ⟨6,5,c,d⟩ = true := by decide +kernel
private theorem page6_6 : ∀ c d : F, census ⟨6,6,c,d⟩ = true := by decide +kernel
private theorem page6_7 : ∀ c d : F, census ⟨6,7,c,d⟩ = true := by decide +kernel
private theorem page6_8 : ∀ c d : F, census ⟨6,8,c,d⟩ = true := by decide +kernel
private theorem page6_9 : ∀ c d : F, census ⟨6,9,c,d⟩ = true := by decide +kernel
private theorem page6_10 : ∀ c d : F, census ⟨6,10,c,d⟩ = true := by decide +kernel
private theorem page6_11 : ∀ c d : F, census ⟨6,11,c,d⟩ = true := by decide +kernel
private theorem page6_12 : ∀ c d : F, census ⟨6,12,c,d⟩ = true := by decide +kernel
private theorem page6_13 : ∀ c d : F, census ⟨6,13,c,d⟩ = true := by decide +kernel
private theorem page6_14 : ∀ c d : F, census ⟨6,14,c,d⟩ = true := by decide +kernel
private theorem page6_15 : ∀ c d : F, census ⟨6,15,c,d⟩ = true := by decide +kernel
theorem page6 : ∀ b c d : F, census ⟨6,b,c,d⟩ = true := all16 _ page6_0 page6_1 page6_2 page6_3 page6_4 page6_5 page6_6 page6_7 page6_8 page6_9 page6_10 page6_11 page6_12 page6_13 page6_14 page6_15

theorem page7 : ∀ b c d : F, census ⟨7,b,c,d⟩ = true := by
  intro b c d
  have odd : ((7 : F).val % 2 != 0) = true := by decide
  simp [census,odd]
end Matmul4x4.Proofs.MajorLeafCensus
end

section
namespace Matmul4x4.Proofs.MajorLeafCensus
open MajorLeafTables MajorLeafCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 200000000

private theorem page4_0 : ∀ c d : F, census ⟨4,0,c,d⟩ = true := by decide +kernel
private theorem page4_1 : ∀ c d : F, census ⟨4,1,c,d⟩ = true := by decide +kernel
private theorem page4_2 : ∀ c d : F, census ⟨4,2,c,d⟩ = true := by decide +kernel
private theorem page4_3 : ∀ c d : F, census ⟨4,3,c,d⟩ = true := by decide +kernel
private theorem page4_4 : ∀ c d : F, census ⟨4,4,c,d⟩ = true := by decide +kernel
private theorem page4_5 : ∀ c d : F, census ⟨4,5,c,d⟩ = true := by decide +kernel
private theorem page4_6 : ∀ c d : F, census ⟨4,6,c,d⟩ = true := by decide +kernel
private theorem page4_7 : ∀ c d : F, census ⟨4,7,c,d⟩ = true := by decide +kernel
private theorem page4_8 : ∀ c d : F, census ⟨4,8,c,d⟩ = true := by decide +kernel
private theorem page4_9 : ∀ c d : F, census ⟨4,9,c,d⟩ = true := by decide +kernel
private theorem page4_10 : ∀ c d : F, census ⟨4,10,c,d⟩ = true := by decide +kernel
private theorem page4_11 : ∀ c d : F, census ⟨4,11,c,d⟩ = true := by decide +kernel
private theorem page4_12 : ∀ c d : F, census ⟨4,12,c,d⟩ = true := by decide +kernel
private theorem page4_13 : ∀ c d : F, census ⟨4,13,c,d⟩ = true := by decide +kernel
private theorem page4_14 : ∀ c d : F, census ⟨4,14,c,d⟩ = true := by decide +kernel
private theorem page4_15 : ∀ c d : F, census ⟨4,15,c,d⟩ = true := by decide +kernel
theorem page4 : ∀ b c d : F, census ⟨4,b,c,d⟩ = true := all16 _ page4_0 page4_1 page4_2 page4_3 page4_4 page4_5 page4_6 page4_7 page4_8 page4_9 page4_10 page4_11 page4_12 page4_13 page4_14 page4_15

theorem page5 : ∀ b c d : F, census ⟨5,b,c,d⟩ = true := by
  intro b c d
  have odd : ((5 : F).val % 2 != 0) = true := by decide
  simp [census,odd]
end Matmul4x4.Proofs.MajorLeafCensus
end

section
namespace Matmul4x4.Proofs.MajorLeafCensus
open MajorLeafTables MajorLeafCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 200000000

private theorem page2_0 : ∀ c d : F, census ⟨2,0,c,d⟩ = true := by decide +kernel
private theorem page2_1 : ∀ c d : F, census ⟨2,1,c,d⟩ = true := by decide +kernel
private theorem page2_2 : ∀ c d : F, census ⟨2,2,c,d⟩ = true := by decide +kernel
private theorem page2_3 : ∀ c d : F, census ⟨2,3,c,d⟩ = true := by decide +kernel
private theorem page2_4 : ∀ c d : F, census ⟨2,4,c,d⟩ = true := by decide +kernel
private theorem page2_5 : ∀ c d : F, census ⟨2,5,c,d⟩ = true := by decide +kernel
private theorem page2_6 : ∀ c d : F, census ⟨2,6,c,d⟩ = true := by decide +kernel
private theorem page2_7 : ∀ c d : F, census ⟨2,7,c,d⟩ = true := by decide +kernel
private theorem page2_8 : ∀ c d : F, census ⟨2,8,c,d⟩ = true := by decide +kernel
private theorem page2_9 : ∀ c d : F, census ⟨2,9,c,d⟩ = true := by decide +kernel
private theorem page2_10 : ∀ c d : F, census ⟨2,10,c,d⟩ = true := by decide +kernel
private theorem page2_11 : ∀ c d : F, census ⟨2,11,c,d⟩ = true := by decide +kernel
private theorem page2_12 : ∀ c d : F, census ⟨2,12,c,d⟩ = true := by decide +kernel
private theorem page2_13 : ∀ c d : F, census ⟨2,13,c,d⟩ = true := by decide +kernel
private theorem page2_14 : ∀ c d : F, census ⟨2,14,c,d⟩ = true := by decide +kernel
private theorem page2_15 : ∀ c d : F, census ⟨2,15,c,d⟩ = true := by decide +kernel
theorem page2 : ∀ b c d : F, census ⟨2,b,c,d⟩ = true := all16 _ page2_0 page2_1 page2_2 page2_3 page2_4 page2_5 page2_6 page2_7 page2_8 page2_9 page2_10 page2_11 page2_12 page2_13 page2_14 page2_15

theorem page3 : ∀ b c d : F, census ⟨3,b,c,d⟩ = true := by
  intro b c d
  have odd : ((3 : F).val % 2 != 0) = true := by decide
  simp [census,odd]
end Matmul4x4.Proofs.MajorLeafCensus
end

section
namespace Matmul4x4.Proofs.MajorLeafCensus
open MajorLeafTables MajorLeafCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 200000000

private theorem page14_0 : ∀ c d : F, census ⟨14,0,c,d⟩ = true := by decide +kernel
private theorem page14_1 : ∀ c d : F, census ⟨14,1,c,d⟩ = true := by decide +kernel
private theorem page14_2 : ∀ c d : F, census ⟨14,2,c,d⟩ = true := by decide +kernel
private theorem page14_3 : ∀ c d : F, census ⟨14,3,c,d⟩ = true := by decide +kernel
private theorem page14_4 : ∀ c d : F, census ⟨14,4,c,d⟩ = true := by decide +kernel
private theorem page14_5 : ∀ c d : F, census ⟨14,5,c,d⟩ = true := by decide +kernel
private theorem page14_6 : ∀ c d : F, census ⟨14,6,c,d⟩ = true := by decide +kernel
private theorem page14_7 : ∀ c d : F, census ⟨14,7,c,d⟩ = true := by decide +kernel
private theorem page14_8 : ∀ c d : F, census ⟨14,8,c,d⟩ = true := by decide +kernel
private theorem page14_9 : ∀ c d : F, census ⟨14,9,c,d⟩ = true := by decide +kernel
private theorem page14_10 : ∀ c d : F, census ⟨14,10,c,d⟩ = true := by decide +kernel
private theorem page14_11 : ∀ c d : F, census ⟨14,11,c,d⟩ = true := by decide +kernel
private theorem page14_12 : ∀ c d : F, census ⟨14,12,c,d⟩ = true := by decide +kernel
private theorem page14_13 : ∀ c d : F, census ⟨14,13,c,d⟩ = true := by decide +kernel
private theorem page14_14 : ∀ c d : F, census ⟨14,14,c,d⟩ = true := by decide +kernel
private theorem page14_15 : ∀ c d : F, census ⟨14,15,c,d⟩ = true := by decide +kernel
theorem page14 : ∀ b c d : F, census ⟨14,b,c,d⟩ = true := all16 _ page14_0 page14_1 page14_2 page14_3 page14_4 page14_5 page14_6 page14_7 page14_8 page14_9 page14_10 page14_11 page14_12 page14_13 page14_14 page14_15

theorem page15 : ∀ b c d : F, census ⟨15,b,c,d⟩ = true := by
  intro b c d
  have odd : ((15 : F).val % 2 != 0) = true := by decide
  simp [census,odd]
end Matmul4x4.Proofs.MajorLeafCensus
end

section
namespace Matmul4x4.Proofs.MajorLeafCensus
open MajorLeafTables MajorLeafCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 200000000

private theorem page12_0 : ∀ c d : F, census ⟨12,0,c,d⟩ = true := by decide +kernel
private theorem page12_1 : ∀ c d : F, census ⟨12,1,c,d⟩ = true := by decide +kernel
private theorem page12_2 : ∀ c d : F, census ⟨12,2,c,d⟩ = true := by decide +kernel
private theorem page12_3 : ∀ c d : F, census ⟨12,3,c,d⟩ = true := by decide +kernel
private theorem page12_4 : ∀ c d : F, census ⟨12,4,c,d⟩ = true := by decide +kernel
private theorem page12_5 : ∀ c d : F, census ⟨12,5,c,d⟩ = true := by decide +kernel
private theorem page12_6 : ∀ c d : F, census ⟨12,6,c,d⟩ = true := by decide +kernel
private theorem page12_7 : ∀ c d : F, census ⟨12,7,c,d⟩ = true := by decide +kernel
private theorem page12_8 : ∀ c d : F, census ⟨12,8,c,d⟩ = true := by decide +kernel
private theorem page12_9 : ∀ c d : F, census ⟨12,9,c,d⟩ = true := by decide +kernel
private theorem page12_10 : ∀ c d : F, census ⟨12,10,c,d⟩ = true := by decide +kernel
private theorem page12_11 : ∀ c d : F, census ⟨12,11,c,d⟩ = true := by decide +kernel
private theorem page12_12 : ∀ c d : F, census ⟨12,12,c,d⟩ = true := by decide +kernel
private theorem page12_13 : ∀ c d : F, census ⟨12,13,c,d⟩ = true := by decide +kernel
private theorem page12_14 : ∀ c d : F, census ⟨12,14,c,d⟩ = true := by decide +kernel
private theorem page12_15 : ∀ c d : F, census ⟨12,15,c,d⟩ = true := by decide +kernel
theorem page12 : ∀ b c d : F, census ⟨12,b,c,d⟩ = true := all16 _ page12_0 page12_1 page12_2 page12_3 page12_4 page12_5 page12_6 page12_7 page12_8 page12_9 page12_10 page12_11 page12_12 page12_13 page12_14 page12_15

theorem page13 : ∀ b c d : F, census ⟨13,b,c,d⟩ = true := by
  intro b c d
  have odd : ((13 : F).val % 2 != 0) = true := by decide
  simp [census,odd]
end Matmul4x4.Proofs.MajorLeafCensus
end

section
namespace Matmul4x4.Proofs.MajorLeafCensus
open MajorLeafTables MajorLeafCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 200000000

private theorem page10_0 : ∀ c d : F, census ⟨10,0,c,d⟩ = true := by decide +kernel
private theorem page10_1 : ∀ c d : F, census ⟨10,1,c,d⟩ = true := by decide +kernel
private theorem page10_2 : ∀ c d : F, census ⟨10,2,c,d⟩ = true := by decide +kernel
private theorem page10_3 : ∀ c d : F, census ⟨10,3,c,d⟩ = true := by decide +kernel
private theorem page10_4 : ∀ c d : F, census ⟨10,4,c,d⟩ = true := by decide +kernel
private theorem page10_5 : ∀ c d : F, census ⟨10,5,c,d⟩ = true := by decide +kernel
private theorem page10_6 : ∀ c d : F, census ⟨10,6,c,d⟩ = true := by decide +kernel
private theorem page10_7 : ∀ c d : F, census ⟨10,7,c,d⟩ = true := by decide +kernel
private theorem page10_8 : ∀ c d : F, census ⟨10,8,c,d⟩ = true := by decide +kernel
private theorem page10_9 : ∀ c d : F, census ⟨10,9,c,d⟩ = true := by decide +kernel
private theorem page10_10 : ∀ c d : F, census ⟨10,10,c,d⟩ = true := by decide +kernel
private theorem page10_11 : ∀ c d : F, census ⟨10,11,c,d⟩ = true := by decide +kernel
private theorem page10_12 : ∀ c d : F, census ⟨10,12,c,d⟩ = true := by decide +kernel
private theorem page10_13 : ∀ c d : F, census ⟨10,13,c,d⟩ = true := by decide +kernel
private theorem page10_14 : ∀ c d : F, census ⟨10,14,c,d⟩ = true := by decide +kernel
private theorem page10_15 : ∀ c d : F, census ⟨10,15,c,d⟩ = true := by decide +kernel
theorem page10 : ∀ b c d : F, census ⟨10,b,c,d⟩ = true := all16 _ page10_0 page10_1 page10_2 page10_3 page10_4 page10_5 page10_6 page10_7 page10_8 page10_9 page10_10 page10_11 page10_12 page10_13 page10_14 page10_15

theorem page11 : ∀ b c d : F, census ⟨11,b,c,d⟩ = true := by
  intro b c d
  have odd : ((11 : F).val % 2 != 0) = true := by decide
  simp [census,odd]
end Matmul4x4.Proofs.MajorLeafCensus
end

section
namespace Matmul4x4.Proofs.MajorLeafCensus
open MajorLeafTables MajorLeafCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 200000000

private theorem page0_0 : ∀ c d : F, census ⟨0,0,c,d⟩ = true := by decide +kernel
private theorem page0_1 : ∀ c d : F, census ⟨0,1,c,d⟩ = true := by decide +kernel
private theorem page0_2 : ∀ c d : F, census ⟨0,2,c,d⟩ = true := by decide +kernel
private theorem page0_3 : ∀ c d : F, census ⟨0,3,c,d⟩ = true := by decide +kernel
private theorem page0_4 : ∀ c d : F, census ⟨0,4,c,d⟩ = true := by decide +kernel
private theorem page0_5 : ∀ c d : F, census ⟨0,5,c,d⟩ = true := by decide +kernel
private theorem page0_6 : ∀ c d : F, census ⟨0,6,c,d⟩ = true := by decide +kernel
private theorem page0_7 : ∀ c d : F, census ⟨0,7,c,d⟩ = true := by decide +kernel
private theorem page0_8 : ∀ c d : F, census ⟨0,8,c,d⟩ = true := by decide +kernel
private theorem page0_9 : ∀ c d : F, census ⟨0,9,c,d⟩ = true := by decide +kernel
private theorem page0_10 : ∀ c d : F, census ⟨0,10,c,d⟩ = true := by decide +kernel
private theorem page0_11 : ∀ c d : F, census ⟨0,11,c,d⟩ = true := by decide +kernel
private theorem page0_12 : ∀ c d : F, census ⟨0,12,c,d⟩ = true := by decide +kernel
private theorem page0_13 : ∀ c d : F, census ⟨0,13,c,d⟩ = true := by decide +kernel
private theorem page0_14 : ∀ c d : F, census ⟨0,14,c,d⟩ = true := by decide +kernel
private theorem page0_15 : ∀ c d : F, census ⟨0,15,c,d⟩ = true := by decide +kernel
theorem page0 : ∀ b c d : F, census ⟨0,b,c,d⟩ = true := all16 _ page0_0 page0_1 page0_2 page0_3 page0_4 page0_5 page0_6 page0_7 page0_8 page0_9 page0_10 page0_11 page0_12 page0_13 page0_14 page0_15

theorem page1 : ∀ b c d : F, census ⟨1,b,c,d⟩ = true := by
  intro b c d
  have odd : ((1 : F).val % 2 != 0) = true := by decide
  simp [census,odd]
end Matmul4x4.Proofs.MajorLeafCensus
end

section
namespace Matmul4x4.Proofs.MajorLeafCensus
open MajorLeafCatalogue
theorem checked (m : Major) : census m = true := (all16 (fun a => ∀ b c d : F, census ⟨a,b,c,d⟩=true) page0 page1 page2 page3 page4 page5 page6 page7 page8 page9 page10 page11 page12 page13 page14 page15) m.q0 m.q1 m.q2 m.q3

end Matmul4x4.Proofs.MajorLeafCensus
end

section
namespace Matmul4x4.Proofs.MajorLeafCuts
open MajorLeafTables MajorLeafCatalogue MajorLeafWeights MajorLeafCensus CharacterRows Pigeonhole
abbrev F := Fin 16
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Cut characters are nonzero and annihilate every compatible nonzero leaf tag. -/
def Annihilates (m : Major) (q : Nat) : Prop := ∀ f : F, q.testBit f.val = true →
    0<f.val ∧ ∀ t : F, (tags m).testBit t.val = true → charBit f t = false

def Annihilator (m : Major) : Prop := ∃ f : F, 0<f.val ∧
  ∀ t : F, (tags m).testBit t.val = true → charBit f t = false

def WeightedCut (m : Major) (q : Nat) : Prop := pop q=10 ∧
  (∀ t : F, (tags m).testBit t.val = true → pop (q &&& seen t) ≤ 4) ∧
  ∀ t u : F, pop (q &&& (seen t ||| seen u)) ≤ 9

private theorem selector_zero (m : Major) (h0 : has m 0 = false) : m.q0.val%2=0 := by
  change m.q0.val.testBit 0 = false at h0
  rw [Nat.testBit_zero] at h0
  simp only [decide_eq_false_iff_not] at h0
  omega

private theorem has_word (m : Major) (ha : 0 < pop (orthogonal (tags m))) : Annihilator m := by
  let q := orthogonal (tags m)
  have pos : 0 < pop q := ha
  by_cases h : ∃ f : F, q.testBit f.val = true
  · obtain ⟨f,hf⟩ := h
    exact ⟨f,orthogonal_spec _ _ hf⟩
  · have hz (f : F) : q.testBit f.val = false := Bool.eq_false_iff.mpr (fun hf => h ⟨f,hf⟩)
    rw [pop_spec] at pos
    simp [hz,sumList_const] at pos

private theorem full_word (q : Nat) (h0 : q.testBit 0=false) (hp : pop q=15)
    (f : F) (hf : 0<f.val) : q.testBit f.val=true := by
  by_cases hit : q.testBit f.val=true
  · exact hit
  · have hr : ∀ t : F, 0<t.val → sumList (fun i : F => if i=0 ∨ i=t then 0 else 1) points = 14 := by decide
    have bound := sumList_le (fun t : F => (q.testBit t.val).toNat)
      (fun i : F => if i=0 ∨ i=f then 0 else 1) points (by
        intro t _
        by_cases h : t=0 ∨ t=f
        · rcases h with h|h <;> subst t
          · change (q.testBit 0).toNat ≤ _; simp [h0]
          · simp [Bool.eq_false_iff.mpr hit]
        · simp [h]; cases q.testBit t.val <;> decide)
    rw [←pop_spec,hr f hf] at bound
    omega

private theorem orth_zero (ts : Nat) : (orthogonal ts).testBit 0 = false := by
  cases h : (orthogonal ts).testBit 0 with
  | false => rfl
  | true => have q := (orthogonal_spec ts (0 : F) h).1; contradiction

private theorem seven_control : pop 254 = 7 ∧ (∀ t : F, pop (254 &&& seen t) ≤ 4) ∧
    ∀ f : F, (254:Nat).testBit f.val = true → 0<f.val := by decide

/-- With two major characters, seven annihilating characters can be chosen so
that an arbitrary leaf tag can account for at most four of them. -/
theorem two_cut (m : Major) (h0 : has m 0=false) (h : size m=2) :
    ∃ q : Nat, pop q=7 ∧ Annihilates m q ∧ ∀ t : F, pop (q &&& seen t) ≤ 4 := by
  have cert := checked m
  simp [census,selector_zero m h0,h] at cert
  let q := orthogonal (tags m)
  have hsize : pop q=7 ∨ pop q=15 := cert.1
  rcases hsize with hs|hs
  · refine ⟨q,hs,orthogonal_spec _,?_⟩
    intro t
    have nz : pop (orthogonal (tags m)) ≠ 0 := by change pop q ≠ 0; omega
    have rest := cert.2
    simp [nz] at rest
    have bound := rest t (all_points t)
    change 2*pop (q &&& seen t) ≤ pop q+1 at bound
    omega
  · refine ⟨254,seven_control.1,?_,seven_control.2.1⟩
    intro f hf
    exact orthogonal_spec _ _ (full_word q (orth_zero _) hs f (seven_control.2.2 f hf))

/-- With three major characters there is a nonzero annihilator. -/
theorem three_cut (m : Major) (h0 : has m 0=false) (h : size m=3) : Annihilator m := by
  have cert := checked m
  simp [census,selector_zero m h0,h] at cert
  apply has_word
  rcases cert.1 with (a|a)|a <;> omega

/-- For a full-span four-major set exactly five tags are eligible. The ten
characters seeing exactly two of those tags yield caps 4 per eligible leaf
and 9 per arbitrary pair of incident tags. -/
theorem four_cut (m : Major) (h0 : has m 0=false) (h : size m=4) :
    Annihilator m ∨ (pop (tags m)=5 ∧ WeightedCut m (weighted (tags m))) := by
  have cert := checked m
  simp [census,selector_zero m h0,h] at cert
  by_cases ha : pop (orthogonal (tags m)) = 0
  · right
    have r := cert.2
    simp [ha] at r
    exact ⟨r.1.1.1,r.1.1.2,fun t ht => by simpa [ht] using r.1.2 t (all_points t),fun t u => r.2 t (all_points t) u (all_points u)⟩
  · exact Or.inl (has_word m (by omega))

/-- The weighted four-major case gives the aggregate bound on the physical
numbers of degree-one and degree-two vertices, allowing zero-tag leaves. -/
theorem four_rank (m : Major) (h0 : has m 0=false) (h : size m=4) (ha : ¬Annihilator m)
    (leaves : List F) (pairs : List (F×F))
    (eligible : ∀ t ∈ leaves, t=0 ∨ (tags m).testBit t.val = true)
    (rank : ∀ f : F, (weighted (tags m)).testBit f.val = true →
      32 ≤ sumList (leafAt f) leaves + sumList (pairAt f) pairs) :
    320 ≤ 4*leaves.length + 9*pairs.length := by
  rcases four_cut m h0 h with dead|⟨_,k,x,y⟩
  · contradiction
  · have res := weighted_count (weighted (tags m)) leaves pairs rank (fun t ht => by
      rcases eligible t ht with eq|good
      · subst t
        have zero : seen 0 = 0 := by decide
        simp [zero,show pop 0=0 by decide]
      · exact x t good) y
    rw [k] at res
    exact res

end Matmul4x4.Proofs.MajorLeafCuts
end

section
namespace Matmul4x4.Proofs.AnnihilatorLeafBudget
open Matmul4x4.Spec Pigeonhole Algebra CharacterRows CharacterIntersection InverseLeaf AllLeafFailures

variable [DecidableEq LinVec]

/-- Distinct physical nonleaves, irrespective of whether their tags are zero. Extra cover
directions have degree zero and never enter this list. -/
def nonleaves (rs : List Row) (ks : List LinVec) :=
  ks.eraseDups.filter (fun x => decide (2≤degree rs x))

theorem mem_nonleaves (rs : List Row) (ks : List LinVec) (x : LinVec) :
    x∈nonleaves rs ks ↔ x∈ks ∧ 2≤degree rs x := by simp [nonleaves]

omit [DecidableEq LinVec] in


noncomputable def incompatible (rs : List Row) (ks : List LinVec) :=
  (leaves rs ks).filter (fun x => decide ((label rs x).tag∉compatibleTags (high rs ks)))

theorem label_of_incident (rs : List Row) (ks : List LinVec) (x : LinVec)
    (hx : x∈leaves rs ks) (r : Row) (hr : r∈rs) (side : r.u=x ∨ r.v=x) :
    (label rs x).tag=r.tag := by
  obtain ⟨_,l,hl⟩ := (mem_leaves rs ks x).mp hx
  rw [label_eq rs x l hl]
  obtain ⟨_,_,pre,s,post,split,htag,_,alone⟩ := hl
  rw [split] at hr
  have no (hm : r∈pre++post) := side.elim (alone r hm).1 (alone r hm).2
  rcases List.mem_append.mp hr with h|h
  · exact (no (List.mem_append_left _ h)).elim
  · rcases List.mem_cons.mp h with rfl|h
    · exact htag.symm
    · exact (no (List.mem_append_right _ h)).elim

private theorem positive_degree (rs : List Row) (r : Row) (x : LinVec) (hr : r∈rs)
    (hi : r.u=x ∨ r.v=x) : 0<degree rs x := by
  obtain ⟨pre,post,rfl⟩ := List.append_of_mem hr
  rcases hi with h|h <;> simp [degree,sumList_append,sumList,h] <;> omega

/-- Cover all visible products in a nonzero annihilating character by every degree≥2
physical direction and precisely the incompatible leaves visible at that character. -/
theorem visible_floor (rs : List Row) (ks : List LinVec) (f : Fin 16) (hf : 0<f.val)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (dark : ∀ t∈compatibleTags (high rs ks), charBit f t=false) :
    32 ≤ (nonleaves rs ks).length +
      ((incompatible rs ks).filter (fun x => charBit f (label rs x).tag)).length := by
  let seen := (incompatible rs ks).filter (fun x => charBit f (label rs x).tag)
  have hc (r : Row) (hr : r∈rs) (lit : charBit f r.tag=true) :
      r.u∈nonleaves rs ks++seen ∧ r.v∈nonleaves rs ks++seen := by
    obtain ⟨hu,hv⟩ := hk r hr
    have ht : 0<r.tag.val := by
      have hz : ∀ f : Fin 16, charBit f 0=false := by decide
      by_cases z : r.tag=0
      · rw [z,hz] at lit
        contradiction
      · have positive : r.tag.val ≠ 0 := fun e => z (Fin.ext e)
        omega
    have endpoint (x : LinVec) (hx : x∈ks) (side : r.u=x ∨ r.v=x) : x∈nonleaves rs ks++seen := by
      by_cases non : 2≤degree rs x
      · exact List.mem_append_left _ ((mem_nonleaves rs ks x).mpr ⟨hx,non⟩)
      · have pos := positive_degree rs r x hr side
        have hxleaf := (operational_leaf rs ks x).mpr ⟨hx,by omega,r,hr,ht,side⟩
        have tag := label_of_incident rs ks x hxleaf r hr side
        have bad : (label rs x).tag ∉ compatibleTags (high rs ks) := by
          intro good
          have opposite := dark _ good
          exact Bool.noConfusion (lit.symm.trans (tag ▸ opposite))
        apply List.mem_append_right _
        exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hxleaf,decide_eq_true bad⟩,tag ▸ lit⟩
    exact ⟨endpoint _ hu (Or.inl rfl),endpoint _ hv (Or.inr rfl)⟩
  obtain ⟨_,ab,ba⟩ := f16Mat_invertible f hf
  have rank := invertible_mat4_imDim_32 ab ba (nonleaves rs ks++seen) (fun i => by
    rw [←he f]; exact selected_iota f rs _ hc i)
  simpa only [List.length_append] using rank

omit [DecidableEq LinVec] in
private theorem count_as_sum {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length=sumList (fun x => b2n (p x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih,Nat.add_comm]

omit [DecidableEq LinVec] in
private theorem sum_swap {α β : Type} (xs : List α) (ys : List β) (g : α → β → Nat) :
    sumList (fun x => sumList (g x) ys) xs =
      sumList (fun y => sumList (fun x => g x y) xs) ys := by
  induction xs with
  | nil => simp [sumList_const]
  | cons x xs ih => simp only [sumList_cons,sumList_add,ih]

/-- Sum the rank demand on an annihilating character family. Leaves with compatible
tags and zero-tag leaves cannot contribute. Each incompatible physical leaf consumes at
least one near failure on this very tagging and appears at most K times in the family. -/
theorem annihilator_budget (rs : List Row) (ks : List LinVec) (A : List (Fin 16)) (K : Nat)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (positive : ∀ f∈A, 0<f.val)
    (dark : ∀ f∈A, ∀ t∈compatibleTags (high rs ks), charBit f t=false)
    (hits : ∀ t : Fin 16, 0<t.val → t∉compatibleTags (high rs ks) →
      (A.filter (fun f => charBit f t)).length≤K) :
    A.length*32 ≤ A.length*(nonleaves rs ks).length + K*sumList (misses rs ks) (near rs ks) := by
  let bad := incompatible rs ks
  have floor := sumList_le (fun _ => 32)
    (fun f => (nonleaves rs ks).length + (bad.filter (fun x => charBit f (label rs x).tag)).length)
    A (fun f hf => visible_floor rs ks f (positive f hf) he hk (dark f hf))
  rw [sumList_add,sumList_const,sumList_const,Nat.mul_comm 32 A.length,
    Nat.mul_comm (nonleaves rs ks).length A.length] at floor
  have exchange :
      sumList (fun f => (bad.filter (fun x => charBit f (label rs x).tag)).length) A =
      sumList (fun x => (A.filter (fun f => charBit f (label rs x).tag)).length) bad := by
    simp only [count_as_sum]
    exact sum_swap A bad _
  rw [exchange] at floor
  have visits (x) (hx : x∈bad) : (A.filter (fun f => charBit f (label rs x).tag)).length≤K := by
    obtain ⟨xl,tb⟩ := List.mem_filter.mp hx
    obtain ⟨_,l,hl⟩ := (mem_leaves rs ks x).mp xl
    have ht : 0<(label rs x).tag.val := label_eq rs x l hl ▸ hl.1
    exact hits _ ht (of_decide_eq_true tb)
  have spend := sumList_le _ (fun _ => K) bad visits
  rw [sumList_const] at spend
  have charged : bad.length ≤ sumList (misses rs ks) (near rs ks) :=
    incompatible_leaf_count rs ks he hk
  exact Nat.le_trans floor (Nat.add_le_add_left (Nat.le_trans spend (Nat.mul_le_mul_left K charged)) _)


end Matmul4x4.Proofs.AnnihilatorLeafBudget
end

section
namespace Matmul4x4.Proofs.PhysicalMajorCuts
open Pigeonhole Algebra CharacterRows CharacterIntersection InverseLeaf TaggedAdjacency
open AllLeafFailures AnnihilatorLeafBudget MajorLeafCatalogue MajorLeafTables MajorLeafWeights
open GlobalEndpointBudget
abbrev F := Fin 16
variable [DecidableEq LinVec]

theorem same_degree (rs : List Row) (x : LinVec) :
    ContractedEndpointBudget.degree rs x = AllLeafFailures.degree rs x := by
  have count (sel : Row → LinVec) (rows : List Row) :
      ((rows.map (fun r => (sel r,r.tag))).filter (fun o => o.1==x)).length =
      sumList (fun r => if sel r=x then 1 else 0) rows := by
    induction rows with
    | nil => rfl
    | cons r rs ih => by_cases h : sel r=x <;> simp [h,ih,Nat.add_comm]
  simp only [ContractedEndpointBudget.degree,GlobalEndpointBudget.tags,star,occurrences,
    List.length_map,List.filter_append,List.length_append,count,AllLeafFailures.degree,sumList_add]

omit [DecidableEq LinVec] in
private theorem dedup_eq {α : Type} [DecidableEq α] (xs : List α) (nd : xs.Nodup) :
    xs.eraseDups=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h := List.nodup_cons.mp nd
    have keep : xs.filter (fun b => !(b==x))=xs := List.filter_eq_self.mpr (fun b hb => by
      have ne : b≠x := fun e => h.1 (e ▸ hb)
      simp [ne])
    rw [List.eraseDups_cons,keep,ih h.2]

theorem same_nonleaves (rs : List Row) (ks : List LinVec) (nd : ks.Nodup) :
    (nonleaves rs ks).length = ContractedEndpointBudget.N rs ks := by
  simp only [nonleaves,dedup_eq ks nd,ContractedEndpointBudget.N,same_degree]

omit [DecidableEq LinVec] in
private theorem term_le {V : Type} (w : V → Nat) (xs : List V) (x : V) (hx : x∈xs) :
    w x ≤ sumList w xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl|h
    · simp
    · exact Nat.le_trans (ih h) (Nat.le_add_left _ _)

private theorem tags_mem (rs : List Row) (x : LinVec) (t : F) (h : t∈GlobalEndpointBudget.tags rs x) :
    ∃ r∈rs, r.tag=t ∧ (r.u=x ∨ r.v=x) := by
  obtain ⟨⟨v,s⟩,hs,rfl⟩ := List.mem_map.mp h
  obtain ⟨ho,eq⟩ := List.mem_filter.mp hs
  change (v==x)=true at eq
  have hx : v=x := eq_of_beq eq
  rcases List.mem_append.mp ho with hu|hv
  · obtain ⟨r,hr,e⟩ := List.mem_map.mp hu
    exact ⟨r,hr,congrArg Prod.snd e,Or.inl ((congrArg Prod.fst e).trans hx)⟩
  · obtain ⟨r,hr,e⟩ := List.mem_map.mp hv
    exact ⟨r,hr,congrArg Prod.snd e,Or.inr ((congrArg Prod.fst e).trans hx)⟩

def actualMajor (rs : List Row) (ks : List LinVec) :=
  ofPredicate (fun f : F => decide (0<f.val ∧ 34≤(active rs f ks).length))

theorem actual_zero (rs : List Row) (ks : List LinVec) : has (actualMajor rs ks) 0=false := by
  simp [actualMajor,has_ofPredicate]

omit [DecidableEq LinVec] in
private theorem bool_count (b : Bool) : b.toNat=b2n b := by cases b <;> rfl

theorem actual_size (rs : List Row) (ks : List LinVec) :
    size (actualMajor rs ks) = (AllLeafFailures.high rs ks).length := by
  rw [actualMajor,size_ofPredicate]
  simp only [high,show points=finList 16 by decide,bool_count,count_indicator]

omit [DecidableEq LinVec] in
private theorem outside_zero (H : List F) (t l : F) :
    outsideCount H t l=0 ↔ ∀ f : F, InversePairingCharacter.failed t l f=true → f∈H := by
  constructor
  · intro h f fail
    by_cases mem : f∈H
    · exact mem
    · have w := term_le (fun f => if f∈H then 0 else b2n (InversePairingCharacter.failed t l f))
        (finList 16) f (mem_finList f)
      change _ ≤ outsideCount H t l at w
      simp [mem,fail,h] at w
  · intro h
    change sumList _ _ = 0
    have zero (f : F) : (if f∈H then 0 else b2n (InversePairingCharacter.failed t l f))=0 := by
      cases hm : InversePairingCharacter.failed t l f with
      | false => simp
      | true => simp [h f hm]
    simp only [zero,sumList_const,Nat.zero_mul]

theorem actual_eligible (rs : List Row) (ks : List LinVec) (t : F) :
    (MajorLeafCatalogue.tags (actualMajor rs ks)).testBit t.val=true ↔
      t∈compatibleTags (AllLeafFailures.high rs ks) := by
  rw [eligible_iff]
  simp only [actualMajor,has_ofPredicate,compatibleTags,List.mem_filter,mem_finList,true_and,
    decide_eq_true_eq,compatible_iff,outside_zero,AllLeafFailures.high]

def cutChars (q : Nat) := points.filter (fun f => q.testBit f.val)

omit [DecidableEq LinVec] in
theorem cut_size (q : Nat) : (cutChars q).length=pop q := by
  simp only [cutChars,pop_spec,bool_count,count_indicator]

omit [DecidableEq LinVec] in
theorem cut_hits (q : Nat) (t : F) :
    ((cutChars q).filter (fun f => charBit f t)).length=pop (q &&& seen t) := by
  simp only [cutChars,List.filter_filter,pop_spec,Nat.testBit_and,seen_spec,bool_count,count_indicator]
  congr 1
  apply List.filter_congr
  intro f _
  apply Bool.and_comm

private def oneTag : List F → Option F
  | [t] => some t
  | _ => none

private def twoTags : List F → Option (F×F)
  | [a,b] => some (a,b)
  | _ => none

def singles (rs : List Row) (ks : List LinVec) := ks.filterMap (fun x => oneTag (GlobalEndpointBudget.tags rs x))
def pairs (rs : List Row) (ks : List LinVec) := ks.filterMap (fun x => twoTags (GlobalEndpointBudget.tags rs x))

/-- Facts about a genuinely degree-one or degree-two cover; all three equalities are
about the same list of physical keys, which may include zero-tag stars. -/
theorem split_stars (rs : List Row) (ks : List LinVec) (f : F)
    (bounds : ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x ∧ ContractedEndpointBudget.degree rs x≤2) :
    (singles rs ks).length + (pairs rs ks).length = ks.length ∧
    (pairs rs ks).length = ContractedEndpointBudget.N rs ks ∧
    sumList (fun x => b2n ((GlobalEndpointBudget.tags rs x).any (charBit f))) ks =
      sumList (leafAt f) (singles rs ks) + sumList (pairAt f) (pairs rs ks) := by
  induction ks with
  | nil => simp [singles,pairs,ContractedEndpointBudget.N]
  | cons x ks ih =>
    obtain ⟨a,b,c⟩ := ih (fun k hk => bounds k (List.Mem.tail _ hk))
    have low := bounds x (List.Mem.head _)
    change 0 < (GlobalEndpointBudget.tags rs x).length ∧ (GlobalEndpointBudget.tags rs x).length≤2 at low
    cases ts : GlobalEndpointBudget.tags rs x with
    | nil => simp [ts] at low
    | cons t tl =>
      cases tl with
      | nil =>
        simp only [singles,pairs, List.filterMap_cons,ts,oneTag,twoTags,List.length_cons,
          ContractedEndpointBudget.N,ContractedEndpointBudget.degree,List.filter_cons, sumList_cons,
          List.any_cons,List.any_nil,Bool.or_false] at a b c ⊢
        simp only [List.length_nil,Nat.reduceAdd, Nat.reduceLeDiff,decide_false, Bool.false_eq_true, ite_false]
        simp only [leafAt,bool_count] at *
        omega
      | cons u tl =>
        cases tl with
        | nil =>
          simp only [singles,pairs, List.filterMap_cons,ts,oneTag,twoTags,List.length_cons,
            ContractedEndpointBudget.N,ContractedEndpointBudget.degree,List.filter_cons, sumList_cons,
            List.any_cons,List.any_nil,Bool.or_false] at a b c ⊢
          simp only [List.length_nil,Nat.reduceAdd,Nat.reduceLeDiff,decide_true,ite_true,List.length_cons]
          simp only [pairAt,bool_count] at *
          omega
        | cons v vs => simp [ts] at low



omit [DecidableEq LinVec] in
private theorem single_shape (ts : List F) (t : F) (h : oneTag ts=some t) : ts=[t] := by
  cases ts with
  | nil => contradiction
  | cons x xs =>
    cases xs with
    | nil => change some x=some t at h; rw [Option.some.inj h]
    | cons => contradiction

theorem singleton_eligible (rs : List Row) (ks : List LinVec)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (noNear : (AllLeafFailures.near rs ks).length=0) (t : F) (ht : t∈singles rs ks) :
    t=0 ∨ t∈compatibleTags (AllLeafFailures.high rs ks) := by
  by_cases hz : t=0
  · exact Or.inl hz
  right
  have pt : 0<t.val := Nat.pos_of_ne_zero (fun e => hz (Fin.ext e))
  obtain ⟨x,hx,one⟩ := List.mem_filterMap.mp ht
  have star := single_shape _ _ one
  have deg : AllLeafFailures.degree rs x=1 := by
    rw [←same_degree]
    change (GlobalEndpointBudget.tags rs x).length=1
    rw [star]; rfl
  have mem : t∈GlobalEndpointBudget.tags rs x := star ▸ List.Mem.head _
  obtain ⟨r,hr,tag,side⟩ := tags_mem rs x t mem
  have raw := (operational_leaf rs ks x).mpr ⟨hx,deg,r,hr,tag ▸ pt,side⟩
  have lt := (label_of_incident rs ks x raw r hr side).trans tag
  have inadmissible := incompatible_leaf_count rs ks he hk
  rw [List.length_eq_zero_iff.mp noNear, sumList_nil] at inadmissible
  have clear := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero inadmissible)
  by_cases good : t∈compatibleTags (AllLeafFailures.high rs ks)
  · exact good
  · have xin : x∈(leaves rs ks).filter (fun x => decide ((label rs x).tag∉compatibleTags (AllLeafFailures.high rs ks))) :=
      List.mem_filter.mpr ⟨raw,decide_eq_true (lt ▸ good)⟩
    exact False.elim (List.not_mem_nil (clear ▸ xin))

theorem small_stars (rs : List Row) (ks : List LinVec)
    (hb : ContractedEndpointBudget.B rs ks=0)
    (used : ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x) :
    ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x ∧ ContractedEndpointBudget.degree rs x≤2 := by
  intro x hx
  have charge := term_le (fun k => ContractedEndpointBudget.degree rs k - 2) ks x hx
  change sumList (fun k => ContractedEndpointBudget.degree rs k-2) ks=0 at hb
  rw [hb] at charge
  exact ⟨used x hx,by omega⟩

/-- Physical degree-1 and degree-2 stars carry the weighted cut's actual rank demand.
Zero-tag singletons contribute zero. The bound counts every nonleaf once in N. -/
theorem weighted_budget (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x)
    (hb : ContractedEndpointBudget.B rs ks=0) (hn : (AllLeafFailures.near rs ks).length=0)
    (q : Nat) (qh : pop q=10) (qpos : ∀ f : F, q.testBit f.val=true → 0<f.val)
    (leaf : ∀ t∈compatibleTags (AllLeafFailures.high rs ks), pop (q &&& seen t)≤4)
    (pair : ∀ t u : F, pop (q &&& (seen t ||| seen u))≤9) :
    320 ≤ 4*(ks.length-ContractedEndpointBudget.N rs ks)+9*ContractedEndpointBudget.N rs ks := by
  have sizes := small_stars rs ks hb used
  have parts := split_stars rs ks 0 sizes
  have wl (f : F) (hit : q.testBit f.val=true) :
      32≤sumList (leafAt f) (singles rs ks)+sumList (pairAt f) (pairs rs ks) := by
    obtain ⟨_,ab,ba⟩ := f16Mat_invertible f (qpos f hit)
    have rank := invertible_mat4_imDim_32 ab ba (active rs f ks) (fun i => by
      rw [←he f]; exact selected_iota f rs _ (active_cover rs f ks hk) i)
    rw [←(split_stars rs ks f sizes).2.2, count_indicator]
    simpa only [active,active_filter ks _ nd,GlobalEndpointBudget.tags] using rank
  have caps (t : F) (ht : t∈singles rs ks) : pop (q &&& seen t)≤4 := by
    rcases singleton_eligible rs ks he hk hn t ht with h|h
    · subst t; simp [show seen 0=0 by decide,show pop 0=0 by decide]
    · exact leaf t h
  have price := weighted_count q (singles rs ks) (pairs rs ks) wl caps pair
  rw [qh] at price
  omega

/-- Transfer a finite orthogonal-bitmask result to the contracted nonleaf count and
the canonical near failures. The catalogue may choose any mask with the stated caps. -/
theorem two_from_mask (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (q : Nat) (size : pop q = 7)
    (dark : ∀ f : F, q.testBit f.val=true → 0<f.val ∧
      ∀ t : F, (MajorLeafCatalogue.tags (actualMajor rs ks)).testBit t.val=true → charBit f t=false)
    (hits : ∀ t : F, pop (q &&& seen t)≤4) :
    224 ≤ 7*ContractedEndpointBudget.N rs ks + 4*sumList (misses rs ks) (AllLeafFailures.near rs ks) := by
  have bits (f : F) (hf : f∈cutChars q) := (List.mem_filter.mp hf).2
  have charge := annihilator_budget rs ks (cutChars q) 4 he hk
    (fun f hf => (dark f (bits f hf)).1)
    (fun f hf t ht => (dark f (bits f hf)).2 t ((actual_eligible rs ks t).2 ht))
    (fun t _ _ => (cut_hits q t) ▸ hits t)
  simpa only [cut_size,size,same_nonleaves rs ks nd] using charge

theorem one_from_point (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (f : F) (hf : 0<f.val)
    (dark : ∀ t : F, (MajorLeafCatalogue.tags (actualMajor rs ks)).testBit t.val=true → charBit f t=false) :
    32 ≤ ContractedEndpointBudget.N rs ks + sumList (misses rs ks) (AllLeafFailures.near rs ks) := by
  have charge := annihilator_budget rs ks [f] 1 he hk
    (fun g h => (List.mem_singleton.mp h) ▸ hf)
    (fun g hg t ht => (List.mem_singleton.mp hg) ▸ dark t ((actual_eligible rs ks t).2 ht))
    (fun _ _ _ => List.length_filter_le ..)
  simpa only [List.length_cons,List.length_nil,Nat.zero_add,Nat.one_mul,same_nonleaves rs ks nd] using charge

end Matmul4x4.Proofs.PhysicalMajorCuts
end

section
namespace Matmul4x4.Proofs.ContractedEndpointBudget
open Pigeonhole Algebra CharacterRows CharacterIntersection TaggedAdjacency EndpointStarBudget
open PhysicalCharacterBudget GlobalEndpointBudget

variable [DecidableEq LinVec]

private theorem active_zero (rs : List Row) (ks : List LinVec) (nd : ks.Nodup) : active rs 0 ks=[] := by
  rw [active,active_filter ks _ nd]
  apply List.filter_eq_nil_iff.mpr
  intro k _
  have off : ∀ t : F, charBit 0 t=false := by decide
  simp [off]

theorem near_eq (rs : List Row) (ks : List LinVec) (nd : ks.Nodup) :
    AllLeafFailures.near rs ks = near (fun f => (active rs f ks).length) := by
  apply List.filter_congr
  intro f _
  by_cases z : f=0
  · subst f; simp [active_zero rs ks nd]
  · have pos := Nat.pos_of_ne_zero (fun h => z (Fin.ext h))
    simp [pos]

theorem high_eq (rs : List Row) (ks : List LinVec) (nd : ks.Nodup) :
    AllLeafFailures.high rs ks = major (fun f => (active rs f ks).length) := by
  apply List.filter_congr
  intro f _
  by_cases z : f=0
  · subst f; simp [active_zero rs ks nd]
  · have pos := Nat.pos_of_ne_zero (fun h => z (Fin.ext h))
    simp [pos]

omit [DecidableEq LinVec] in
private theorem map_sum {V K : Type} (xs : List V) (g : V → K) (w : K → Nat) :
    sumList w (xs.map g)=sumList (fun x => w (g x)) xs := by
  induction xs <;> simp [sumList, *]

theorem degree_eq (rs : List Row) (k : LinVec) : degree rs k=AllLeafFailures.degree rs k := by
  simp only [degree,tags,star,List.length_map]
  rw [←count_indicator (occurrences rs) (fun t => t.1==k)]
  simp only [occurrences,sumList_append,map_sum,AllLeafFailures.degree,←sumList_add]
  congr 1
  funext r
  by_cases hu : r.u=k <;> by_cases hv : r.v=k <;> simp [hu,hv,b2n]

theorem tag_iff (rs : List Row) (k : LinVec) (t : F) :
    t∈tags rs k ↔ ∃ r∈rs, r.tag=t ∧ (r.u=k ∨ r.v=k) := by
  constructor
  · intro h
    obtain ⟨o,ho,eq⟩ := List.mem_map.mp h
    obtain ⟨ho,hk⟩ := List.mem_filter.mp ho
    rcases List.mem_append.mp ho with ho|ho
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ho
      exact ⟨r,hr,eq,Or.inl (beq_iff_eq.mp hk)⟩
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ho
      exact ⟨r,hr,eq,Or.inr (beq_iff_eq.mp hk)⟩
  · rintro ⟨r,hr,rfl,hit⟩
    apply List.mem_map.mpr
    refine ⟨(k,r.tag),List.mem_filter.mpr ⟨?_,by simp⟩,rfl⟩
    rcases hit with h|h
    · apply List.mem_append_left
      exact List.mem_map.mpr ⟨r,hr,by simp [h]⟩
    · apply List.mem_append_right
      exact List.mem_map.mpr ⟨r,hr,by simp [h]⟩

theorem leaf_lower (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (used : ∀ k∈ks,0<degree rs k) :
    ks.length-N rs ks-Z rs ks ≤ (AllLeafFailures.leaves rs ks).length := by
  let p := fun k => decide (degree rs k=1 ∧ tags rs k≠[0])
  have subset : ks.filter p ⊆ AllLeafFailures.leaves rs ks := by
    intro k hk
    obtain ⟨hm,hp⟩ := List.mem_filter.mp hk
    obtain ⟨hd,hn⟩ := of_decide_eq_true hp
    have len : (tags rs k).length=1 := hd
    obtain ⟨t,ht⟩ := List.length_eq_one_iff.mp len
    have ne : t≠0 := fun h => hn (h ▸ ht)
    have inside : t∈tags rs k := ht ▸ List.Mem.head _
    obtain ⟨r,hr,eq,inc⟩ := (tag_iff rs k t).mp inside
    exact (AllLeafFailures.operational_leaf rs ks k).mpr ⟨hm,(degree_eq rs k).symm.trans hd,
      r,hr,eq ▸ Nat.pos_of_ne_zero (fun h => ne (Fin.ext h)),inc⟩
  let big := fun k => b2n (decide (2≤degree rs k))
  let z := fun k => b2n (tags rs k==[0])
  have bound := sumList_le (fun _ => 1) (fun k => big k + z k + b2n (p k)) ks (by
    intro k hk
    by_cases hg : 2≤degree rs k
    · simp [big,hg,b2n]; omega
    · have one : degree rs k=1 := by have := used k hk; omega
      by_cases zero : tags rs k=[0] <;> simp [big,z,p,one,zero,b2n])
  have bEq : sumList big ks=N rs ks := count_indicator _ _
  have zEq : sumList z ks=Z rs ks := count_indicator _ _
  have l := (List.filter_sublist.nodup nd).length_le_of_subset subset
  rw [sumList_const,Nat.one_mul,sumList_add,sumList_add,bEq,zEq,count_indicator] at bound
  omega

/-- The complete frontier profile with the actual #187 failure count F on its
canonical lists of high and near characters. -/
theorem leaf_profile (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (cover : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (used : ∀ k∈ks,0<degree rs k) (c : Nat) (hc : c≤C rs ks) :
    let H := (AllLeafFailures.high rs ks).length
    let U := (AllLeafFailures.near rs ks).length
    let Fails := sumList (AllLeafFailures.misses rs ks) (AllLeafFailures.near rs ks)
    let spent := 480+2*H+U+2*B rs ks+c+8*Z rs ks
    ks.length+N rs ks+B rs ks=2*rs.length ∧ 2*c≤B rs ks ∧
    spent≤4*ks.length+8*rs.length ∧ Fails≤(2+B rs ks)*U ∧
    (spent=4*ks.length+8*rs.length →
      (∀ k∈ks,4≤degree rs k → degree rs k=4 ∧ weight (tags rs k)=15) ∧
      (0<U → Fails+c*(U-1)≤(2+B rs ks)*U)) ∧
    (ks.length-N rs ks-Z rs ks)*(2-H)≤Fails := by
  have d := AllLeafFailures.double_count rs ks he cover
  have ll := Nat.le_trans (Nat.mul_le_mul_right _ (leaf_lower ks rs nd used)) d.1
  let u := near (fun f => (active rs f ks).length)
  have count : sumList (AllLeafFailures.misses rs ks) (AllLeafFailures.near rs ks) ≤ 2*u.length+
      sumList (fun k => sumList (fun f => ((tags rs k).filter (charBit f)).length-2) u) ks := by
    apply Nat.le_trans d.2 (Nat.le_of_eq _)
    rw [near_eq rs ks nd]
    change sumList (fun f => 2+sumList
      (fun i => selectedDegree (active rs f ks) f rs i-2) (finList (active rs f ks).length)) u=_
    simp only [selected_total ks rs nd,sumList_add,sumList_const,swap u ks]
  have core := profile_of_capacity ks rs nd he cover used c hc _ count
  obtain ⟨p,b,s,f,r⟩ := core
  dsimp only
  rw [high_eq rs ks nd,near_eq rs ks nd] at ll ⊢
  rw [near_eq rs ks nd] at f r
  exact ⟨p,b,s,f,r,ll⟩

end Matmul4x4.Proofs.ContractedEndpointBudget
end

section
namespace Matmul4x4.Proofs.TwoMajorEndpointCut
open Pigeonhole Algebra CharacterRows CharacterIntersection TaggedAdjacency
open MajorLeafCuts (two_cut)
open MajorLeafTables (pop seen)
open EndpointStarBudget (swap)
open PhysicalMajorCuts (cutChars cut_size cut_hits actualMajor actual_zero actual_size actual_eligible)
set_option maxRecDepth 10000

private abbrev F := Fin 16

private def tagXor (t u : F) : F := Fin.ofNat 16 (t.val ^^^ u.val)

private theorem pair_indicator : ∀ (f t u : F),
    2 * b2n (charBit f t || charBit f u) =
      b2n (charBit f t) + b2n (charBit f u) + b2n (charBit f (tagXor t u)) := by decide

private theorem count_pair (cut : List F)
    (cap : ∀ t : F, sumList (fun f => b2n (charBit f t)) cut ≤ 4)
    (t u : F) :
    sumList (fun f => b2n ([t,u].any (charBit f))) cut ≤ 6 := by
  have equality :
      2 * sumList (fun f => b2n (charBit f t || charBit f u)) cut =
      sumList (fun f => b2n (charBit f t)) cut +
      sumList (fun f => b2n (charBit f u)) cut +
      sumList (fun f => b2n (charBit f (tagXor t u))) cut := by
    clear cap
    induction cut with
    | nil => rfl
    | cons f fs ih =>
      simp only [sumList_cons]
      have point := pair_indicator f t u
      omega
  have ht := cap t
  have hu := cap u
  have hx := cap (tagXor t u)
  simp only [List.any_cons,List.any_nil,Bool.or_false]
  omega

open GlobalEndpointBudget ContractedEndpointBudget
open AllLeafFailures (high misses compatibleTags label operational_leaf incompatible_leaf_count)
open AnnihilatorLeafBudget (incompatible label_of_incident)

variable [DecidableEq LinVec]

set_option maxHeartbeats 400000 in
/-- A bivalent direction has at most six visits in the annihilating hyperplane.
Each additional visit is charged to a physical degree beyond two, with one
unit retained at every direction of degree at least four. -/
theorem cut_budget (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (used : ∀ k∈ks,0<degree rs k) (majors : (high rs ks).length=2) :
    224 + C rs ks ≤ 6*N rs ks + B rs ks +
      4*sumList (misses rs ks) (AllLeafFailures.near rs ks) := by
  obtain ⟨q,hq,dark,cap⟩ := two_cut (actualMajor rs ks) (actual_zero rs ks)
    ((actual_size rs ks).trans majors)
  let A := cutChars q
  let bad := incompatible rs ks
  let nonleaf := fun k => decide (2≤degree rs k)
  let large := fun k => decide (4≤degree rs k)
  let visit := fun (f : F) (k : LinVec) => (tags rs k).any (charBit f)
  let litLeaf := fun (f : F) (k : LinVec) => charBit f (label rs k).tag
  have len : A.length=7 := (cut_size _).trans hq
  have single (t : F) : sumList (fun f => b2n (charBit f t)) A ≤ 4 := by
    rw [count_indicator]
    exact (cut_hits q t) ▸ cap t
  have rank (f : F) (hf : f∈A) :
      32≤sumList (fun k => b2n (nonleaf k && visit f k)) ks +
        sumList (fun k => b2n (litLeaf f k)) bad := by
    obtain ⟨pos,ann⟩ := dark f (List.mem_filter.mp hf).2
    have hactive := active_filter ks (occurrences rs) nd f
    have sub : ks.filter (visit f) ⊆
        ks.filter (fun k => nonleaf k && visit f k) ++ bad.filter (litLeaf f) := by
      intro k hm
      obtain ⟨hmem,hvisit⟩ := List.mem_filter.mp hm
      by_cases big : 2≤degree rs k
      · apply List.mem_append_left
        exact List.mem_filter.mpr ⟨hmem, Bool.and_eq_true_iff.mpr ⟨decide_eq_true big,hvisit⟩⟩
      · obtain ⟨tag,hTag,hLit⟩ := List.any_eq_true.mp hvisit
        obtain ⟨r,hr,rfl,side⟩ := (tag_iff rs k tag).mp hTag
        have nonzero : 0<r.tag.val := by
          have hz : ∀ f : F, charBit f 0=false := by decide
          by_cases z : r.tag=0
          · rw [z,hz] at hLit
            contradiction
          · exact Nat.pos_of_ne_zero (fun h => z (Fin.ext h))
        have one : AllLeafFailures.degree rs k=1 := by
          rw [←degree_eq]
          have := used k hmem
          omega
        have leaf := (operational_leaf rs ks k).mpr ⟨hmem,one,r,hr,nonzero,side⟩
        have tag := label_of_incident rs ks k leaf r hr side
        have outside : (label rs k).tag∉compatibleTags (high rs ks) := by
          intro good
          have off := ann _ ((actual_eligible rs ks _).2 good)
          exact Bool.noConfusion (hLit.symm.trans (tag ▸ off))
        exact List.mem_append_right _
          (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨leaf,decide_eq_true outside⟩,show litLeaf f k = true by simpa only [litLeaf,tag] using hLit⟩)
    obtain ⟨_,ab,ba⟩ := f16Mat_invertible f pos
    have h := invertible_mat4_imDim_32 ab ba (active rs f ks) (fun i => by
      rw [←he]; exact InverseLeaf.selected_iota f rs _ (active_cover rs f ks hk) i)
    change 32 ≤ (CharacterCount.activeKeys charBit f ks (occurrences rs)).length at h
    rw [hactive] at h
    have bound := Nat.le_trans h ((List.filter_sublist.nodup nd).length_le_of_subset sub)
    simpa only [List.length_append,←count_indicator] using bound
  have demand := sumList_le _ _ A rank
  rw [sumList_const,len,sumList_add,swap A ks,swap A bad] at demand
  have price := sumList_le (fun k => sumList (fun f => b2n (nonleaf k && visit f k)) A + b2n (large k))
      (fun k => 6*b2n (nonleaf k) + (degree rs k-2)) ks (by
    intro k _
    by_cases big : 2≤degree rs k
    · by_cases two : degree rs k=2
      · have hs : (tags rs k).length=2 := two
        obtain ⟨a,rest,e⟩ := List.length_pos_iff_exists_cons.mp (show 0<(tags rs k).length by omega)
        obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp (by rw [e] at hs; simpa using hs)
        simpa [nonleaf,large,visit,big,two,e,b2n] using count_pair A single a b
      · have upper := sumList_le (fun f => b2n (nonleaf k && visit f k)) (fun _ => 1) A (by
          intro f _
          cases nonleaf k && visit f k <;> decide)
        rw [sumList_const,Nat.one_mul,len] at upper
        have nval : b2n (nonleaf k) = 1 := by simp [nonleaf,big,b2n]
        rw [nval]
        have extra : 7 + b2n (large k) ≤ 6 + (degree rs k-2) := by
          by_cases quad : 4≤degree rs k <;> simp [large,quad,b2n] <;> omega
        exact Nat.le_trans (Nat.add_le_add_right upper _) extra
    · simp [nonleaf,large,big,show ¬4≤degree rs k by omega,b2n,sumList_const])
  have scale : ∀ (xs : List LinVec),
      sumList (fun k => 6*b2n (nonleaf k)) xs=6*sumList (fun k => b2n (nonleaf k)) xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons k ks ih => simp only [sumList_cons,Nat.mul_add,ih]
  rw [sumList_add,sumList_add,scale,count_indicator,count_indicator] at price
  have visits := sumList_le (fun k => sumList (fun f => b2n (litLeaf f k)) A)
      (fun _ => 4) bad (by
    intro k _
    exact single (label rs k).tag)
  rw [sumList_const] at visits
  have charge : bad.length ≤ sumList (misses rs ks) (AllLeafFailures.near rs ks) :=
    incompatible_leaf_count rs ks he hk
  let nonVisits := sumList (fun k => sumList (fun f => b2n (nonleaf k && visit f k)) A) ks
  let leafVisits := sumList (fun k => sumList (fun f => b2n (litLeaf f k)) A) bad
  change 224 ≤ nonVisits + leafVisits at demand
  change nonVisits + C rs ks ≤ 6*N rs ks + B rs ks at price
  change leafVisits ≤ 4*bad.length at visits
  omega

/-- The two-major slice of the 40-product, 44-direction family requires two
near characters. This uses the summed near failure budget on the same rows. -/
theorem low_near_impossible (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (used : ∀ k∈ks,0<degree rs k) (p : rs.length=40) (d : ks.length=44)
    (c : 2≤C rs ks) (hh : (high rs ks).length=2)
    (hu : (AllLeafFailures.near rs ks).length≤1) : False := by
  obtain ⟨total,freq,vis,fail,_,_⟩ := leaf_profile rs ks nd he hk used 2 c
  rw [p,d] at total vis
  rw [hh] at vis
  have cut := cut_budget rs ks nd he hk used hh
  have b : B rs ks ≤ 5 := by omega
  have failureUpper : sumList (misses rs ks) (AllLeafFailures.near rs ks) ≤ 6 := by
    rcases Nat.eq_zero_or_pos (AllLeafFailures.near rs ks).length with zero|pos
    · simp [zero] at fail
      omega
    · have one : (AllLeafFailures.near rs ks).length=1 := by omega
      rw [one,Nat.mul_one] at fail
      omega
  omega

private def plane (t : F) : Nat := 65534 &&& (65535 ^^^ seen t)

omit [DecidableEq LinVec] in
private theorem plane_size : ∀ t : F, t≠0 → pop (plane t)=7 := by decide
omit [DecidableEq LinVec] in
private theorem plane_hits : ∀ t a : F, t≠0 → pop (plane t &&& seen a)≤4 := by decide
omit [DecidableEq LinVec] in
private theorem plane_dark : ∀ t f : F, (plane t).testBit f.val=true →
    0<f.val ∧ charBit f t=false := by decide

set_option maxHeartbeats 400000 in
/-- When all leaves use two tags, their total contribution across the two
annihilating cuts is at most four visits per leaf. -/
theorem two_tag_leaf_budget (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (used : ∀ k∈ks,0<degree rs k) (a b : F) (ha : a≠0) (hb : b≠0)
    (leaf : ∀ k∈ks, degree rs k=1 → tags rs k=[a] ∨ tags rs k=[b]) :
    448 + 2*C rs ks ≤ 4*ks.length + 8*N rs ks + 2*B rs ks := by
  let vis := fun (f : F) (k : LinVec) => b2n ((tags rs k).any (charBit f))
  let cut := fun t => cutChars (plane t)
  let w := fun t k => sumList (fun f => vis f k) (cut t)
  have len (t : F) (ht : t≠0) : (cut t).length=7 := (cut_size _).trans (plane_size t ht)
  have single (t x : F) (ht : t≠0) :
      sumList (fun f => b2n (charBit f x)) (cut t) ≤ 4 := by
    rw [count_indicator]
    exact (cut_hits (plane t) x) ▸ plane_hits t x ht
  have off (t : F) : sumList (fun f => b2n (charBit f t)) (cut t)=0 := by
    have le := sumList_le (fun f => b2n (charBit f t)) (fun _ => 0) (cut t) (by
      intro f hf
      simp [(plane_dark t f (List.mem_filter.mp hf).2).2,b2n])
    simpa [sumList_const] using le
  have rank (t : F) (ht : t≠0) : 224 ≤ sumList (w t) ks := by
    have demand := sumList_le (fun _ => 32) (fun f => sumList (vis f) ks) (cut t) (by
      intro f hf
      obtain ⟨_,ab,ba⟩ := f16Mat_invertible f (plane_dark t f (List.mem_filter.mp hf).2).1
      have rr := invertible_mat4_imDim_32 ab ba (active rs f ks) (fun i => by
        rw [←he]; exact InverseLeaf.selected_iota f rs _ (active_cover rs f ks hk) i)
      change 32 ≤ (CharacterCount.activeKeys charBit f ks (occurrences rs)).length at rr
      rw [active_filter ks _ nd] at rr
      change 32≤sumList (fun k => b2n ((tags rs k).any (charBit f))) ks
      rw [count_indicator]
      exact rr)
    rw [sumList_const,len t ht,swap (cut t) ks] at demand
    exact demand
  let big := fun k => b2n (decide (2≤degree rs k))
  let quad := fun k => b2n (decide (4≤degree rs k))
  let excess := fun k => degree rs k-2
  have point (k : LinVec) (hk' : k∈ks) :
      w a k+w b k+2*quad k ≤ 4+8*big k+2*excess k := by
    have pos := used k hk'
    by_cases one : degree rs k=1
    · have h (t x : F) (e : tags rs k=[x]) :
          w t k = sumList (fun f => b2n (charBit f x)) (cut t) := by simp [w,vis,e]
      rcases leaf k hk' one with e|e
      · rw [h a a e,h b a e,off]
        simpa [big,quad,excess,one,b2n] using single b a hb
      · rw [h a b e,h b b e,off]
        simpa [big,quad,excess,one,b2n] using single a b ha
    · by_cases two : degree rs k=2
      · have L : (tags rs k).length=2 := two
        obtain ⟨u,rest,e⟩ := List.length_pos_iff_exists_cons.mp (show 0<(tags rs k).length by omega)
        obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (by rw [e] at L; simpa using L)
        have wa : w a k≤6 := by simpa only [w,vis,e] using count_pair (cut a) (fun x => single a x ha) u v
        have wb : w b k≤6 := by simpa only [w,vis,e] using count_pair (cut b) (fun x => single b x hb) u v
        simp [big,quad,excess,two,b2n]
        omega
      · have upper (t : F) (ht : t≠0) : w t k≤7 := by
          have le := sumList_le (fun f => vis f k) (fun _ => 1) (cut t) (by
            intro f _
            unfold vis b2n
            split <;> decide)
          simpa only [sumList_const,Nat.one_mul,len t ht] using le
        have wa := upper a ha
        have wb := upper b hb
        have ge : 2≤degree rs k := by omega
        by_cases large : 4≤degree rs k <;> simp [big,quad,excess,ge,large,b2n] <;> omega
  have sum_scale (n : Nat) (g : LinVec → Nat) (xs : List LinVec) :
      sumList (fun k => n*g k) xs = n*sumList g xs := by
    induction xs with
    | nil => simp
    | cons k ks ih => simp only [sumList_cons,Nat.mul_add,ih]
  have bound := sumList_le _ _ ks point
  rw [sumList_add,sumList_add,sumList_add,sumList_add,sum_scale,sum_scale,sum_scale,sumList_const] at bound
  have n : sumList big ks=N rs ks := count_indicator _ _
  have c : sumList quad ks=C rs ks := count_indicator _ _
  have e : sumList excess ks=B rs ks := rfl
  rw [n,c,e] at bound
  have ra := rank a ha
  have rb := rank b hb
  omega

/-- A one-major graph whose near budget equals its number of physical leaves
has exactly one near failure at every such leaf. -/
theorem saturated_leaf_failures (rs : List Row) (ks : List LinVec)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (hh : (high rs ks).length=1)
    (bound : sumList (misses rs ks) (AllLeafFailures.near rs ks) ≤
      (AllLeafFailures.leaves rs ks).length) :
    ∀ k∈AllLeafFailures.leaves rs ks,
      sumList (fun f => b2n (AllLeafFailures.fails rs f k)) (AllLeafFailures.near rs ks) = 1 := by
  let ls := AllLeafFailures.leaves rs ks
  let ns := AllLeafFailures.near rs ks
  let fail := fun k f => b2n (AllLeafFailures.fails rs f k)
  have lower (k : LinVec) (hk' : k∈ls) : 1 ≤ sumList (fail k) ns := by
    have lo := AllLeafFailures.leaf_near_min rs ks k he hk hk'
    simpa [hh] using lo
  have exactSum : sumList (fun k => sumList (fail k) ns) ls ≤ sumList (fun _ => 1) ls := by
    rw [swap ls ns,sumList_const,Nat.one_mul]
    simp only [fail,count_indicator,ls,ns] at bound ⊢
    exact bound
  intro k hk'
  exact (EndpointStarBudget.point_eq ls _ _ lower exactSum k hk').symm

/-- At the archived one-major, two-near counts every live leaf fails exactly
one of the two near characters on the shared program tagging. -/
theorem one_major_profile_saturated (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (used : ∀ k∈ks,0<degree rs k) (p : rs.length=40) (d : ks.length=44)
    (c : 2≤C rs ks) (b : B rs ks=4) (z : Z rs ks=0)
    (hh : (high rs ks).length=1) (hu : (AllLeafFailures.near rs ks).length=2) :
    ∀ k∈AllLeafFailures.leaves rs ks,
      sumList (fun f => b2n (AllLeafFailures.fails rs f k)) (AllLeafFailures.near rs ks) = 1 := by
  obtain ⟨total,_,_,upper,_,_⟩ := leaf_profile rs ks nd he hk used 2 c
  have count := leaf_lower ks rs nd used
  rw [p,d,b] at total
  rw [d,z] at count
  rw [b,hu] at upper
  exact saturated_leaf_failures rs ks he hk hh (by omega)

#print axioms low_near_impossible
#print axioms two_tag_leaf_budget
#print axioms one_major_profile_saturated
end Matmul4x4.Proofs.TwoMajorEndpointCut
end

section
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
namespace Matmul4x4.Proofs.FiveFamilyCounts
def Family (p c vertices : Nat) : Prop := (p=36 ∧ c=0 ∧ vertices=50) ∨ (p=36 ∧ c=1 ∧ vertices=51) ∨ (p=37 ∧ c=2 ∧ vertices=50) ∨ (p=38 ∧ c=2 ∧ vertices=48) ∨ (p=40 ∧ c=2 ∧ vertices=43)
def FamilyInt (p c vertices : Int) : Prop := (p=36 ∧ c=0 ∧ vertices=50) ∨ (p=36 ∧ c=1 ∧ vertices=51) ∨ (p=37 ∧ c=2 ∧ vertices=50) ∨ (p=38 ∧ c=2 ∧ vertices=48) ∨ (p=40 ∧ c=2 ∧ vertices=43)
end Matmul4x4.Proofs.FiveFamilyCounts
end

section
set_option maxHeartbeats 4000000
namespace Matmul4x4.Proofs.FiveFamilyCuts
open FiveFamilyCounts

/-- All scalar inputs are counts on a single physical endpoint multigraph. -/
structure Counts (P c D N B Z H U F : Nat) : Prop where
  incidence : D+N+B=2*P
  frequent : 2*c≤B
  visibility : 480+2*H+U+2*B+c+8*Z≤4*D+8*P
  failures : F≤(2+B)*U
  tight : 480+2*H+U+2*B+c+8*Z=4*D+8*P → 0<U → F+c*(U-1)≤(2+B)*U
  leaves : (D-N-Z)*(2-H)≤F
  two : H=2 → 7*32≤7*N+4*F
  three : H=3 → 32≤N+F
  four : H=4 → U=0 → B=0 → 32≤N ∨ 320≤4*(D-N)+9*N

private theorem case36_0 (N B Z H U F : Nat)
    (h : Counts 36 0 50 N B Z H U F) : False := by
  obtain ⟨inc, freq, vis, fail, sat, leaf, two, three, four⟩ := h
  have hcases : H=0 ∨ H=1 ∨ H=2 ∨ H=3 ∨ H=4 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl
  · have ucases : U=0 ∨ U=1 ∨ U=2 ∨ U=3 ∨ U=4 ∨ U=5 ∨ U=6 ∨ U=7 ∨ U=8 := by omega
    rcases ucases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 ∨ U=1 ∨ U=2 ∨ U=3 ∨ U=4 ∨ U=5 ∨ U=6 := by omega
    rcases ucases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 ∨ U=1 ∨ U=2 ∨ U=3 ∨ U=4 := by omega
    have cut := two rfl
    rcases ucases with rfl|rfl|rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 ∨ U=1 ∨ U=2 := by omega
    have cut := three rfl
    rcases ucases with rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 := by omega
    have cut := four rfl (by omega) (by omega)
    rcases ucases with rfl
    omega

private theorem case36_1 (N B Z H U F : Nat)
    (h : Counts 36 1 51 N B Z H U F) : False := by
  obtain ⟨inc, freq, vis, fail, sat, leaf, two, three, four⟩ := h
  have hcases : H=0 ∨ H=1 ∨ H=2 ∨ H=3 := by omega
  rcases hcases with rfl|rfl|rfl|rfl
  · have ucases : U=0 ∨ U=1 ∨ U=2 ∨ U=3 ∨ U=4 ∨ U=5 ∨ U=6 ∨ U=7 := by omega
    rcases ucases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 ∨ U=1 ∨ U=2 ∨ U=3 ∨ U=4 ∨ U=5 := by omega
    rcases ucases with rfl|rfl|rfl|rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 ∨ U=1 ∨ U=2 ∨ U=3 := by omega
    have cut := two rfl
    rcases ucases with rfl|rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 ∨ U=1 := by omega
    have cut := three rfl
    rcases ucases with rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)

private theorem case37_2 (N B Z H U F : Nat)
    (h : Counts 37 2 50 N B Z H U F) : False := by
  obtain ⟨inc, freq, vis, fail, sat, leaf, two, three, four⟩ := h
  have hcases : H=0 ∨ H=1 ∨ H=2 ∨ H=3 := by omega
  rcases hcases with rfl|rfl|rfl|rfl
  · have ucases : U=0 ∨ U=1 ∨ U=2 ∨ U=3 ∨ U=4 ∨ U=5 ∨ U=6 := by omega
    rcases ucases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 ∨ U=1 ∨ U=2 ∨ U=3 ∨ U=4 := by omega
    rcases ucases with rfl|rfl|rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 ∨ U=1 ∨ U=2 := by omega
    have cut := two rfl
    rcases ucases with rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 := by omega
    have cut := three rfl
    rcases ucases with rfl
    omega

private theorem case38_2 (N B Z H U F : Nat)
    (h : Counts 38 2 48 N B Z H U F) : False := by
  obtain ⟨inc, freq, vis, fail, sat, leaf, two, three, four⟩ := h
  have hcases : H=0 ∨ H=1 ∨ H=2 ∨ H=3 := by omega
  rcases hcases with rfl|rfl|rfl|rfl
  · have ucases : U=0 ∨ U=1 ∨ U=2 ∨ U=3 ∨ U=4 ∨ U=5 ∨ U=6 := by omega
    rcases ucases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 ∨ U=1 ∨ U=2 ∨ U=3 ∨ U=4 := by omega
    rcases ucases with rfl|rfl|rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 ∨ U=1 ∨ U=2 := by omega
    have cut := two rfl
    rcases ucases with rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 := by omega
    have cut := three rfl
    rcases ucases with rfl
    omega

private theorem case40_2 (N B Z H U F : Nat)
    (h : Counts 40 2 43 N B Z H U F) : False := by
  obtain ⟨inc, freq, vis, fail, sat, leaf, two, three, four⟩ := h
  have hcases : H=0 ∨ H=1 := by omega
  rcases hcases with rfl|rfl
  · have ucases : U=0 ∨ U=1 ∨ U=2 := by omega
    rcases ucases with rfl|rfl|rfl
    · omega
    · first | omega | (have fine := sat (by omega) (by decide); omega)
    · first | omega | (have fine := sat (by omega) (by decide); omega)
  · have ucases : U=0 := by omega
    rcases ucases with rfl
    omega

theorem impossible (P c D N B Z H U F : Nat) (fam : Family P c D)
    (h : Counts P c D N B Z H U F) : False := by
  rcases fam with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals first | exact case36_0 _ _ _ _ _ _ h | exact case36_1 _ _ _ _ _ _ h |
    exact case37_2 _ _ _ _ _ _ h | exact case38_2 _ _ _ _ _ _ h | exact case40_2 _ _ _ _ _ _ h

end Matmul4x4.Proofs.FiveFamilyCuts
end

section
namespace Matmul4x4.Proofs.Cap448Profiles
def capacity (p c d b z h u : Nat) :=
  let spent := 480+2*h+u+2*b+c+8*z
  (2+b)*u - (if spent=4*d+8*p then c*(u-1) else 0)

def necessary (p c d b z h u : Nat) : Bool :=
  let n := 2*p-d-b
  let f := capacity p c d b z h u
  decide (d+b≤2*p ∧ 2*c≤b ∧ 480+2*h+u+2*b+c+8*z≤4*d+8*p ∧
    (d-n-z)*(2-h)≤f ∧ (h=2 → 224≤7*n+4*f) ∧
    (h=3 → 32≤n+f) ∧ (h=4 → u=0 → b=0 → 32≤n ∨ 320≤4*(d-n)+9*n))

abbrev Profile := Nat × Nat × Nat × Nat × Nat × Nat × Nat

/-- Multiplications, frequent operands, distinct endpoints, branch excess,
zero-tag leaves, major characters and near characters, respectively. -/
def possibilities : List Profile := [
  (36,0,51,0,0,3,6),
  (36,0,51,0,0,4,1),
  (36,0,51,0,0,4,2),
  (36,0,51,0,0,4,3),
  (36,0,51,0,0,4,4),
  (36,0,51,0,0,5,0),
  (36,0,51,0,0,5,1),
  (36,0,51,0,0,5,2),
  (36,0,51,0,0,6,0),
  (36,0,51,1,0,3,4),
  (36,0,51,1,0,4,0),
  (36,0,51,1,0,4,1),
  (36,0,51,1,0,4,2),
  (36,0,51,1,0,5,0),
  (36,0,51,2,0,4,0),
  (36,1,52,2,0,3,4),
  (36,1,52,2,0,3,5),
  (36,1,52,2,0,4,0),
  (36,1,52,2,0,4,1),
  (36,1,52,2,0,4,2),
  (36,1,52,2,0,4,3),
  (36,1,52,2,0,5,0),
  (36,1,52,2,0,5,1),
  (36,1,52,3,0,4,0),
  (36,1,52,3,0,4,1),
  (37,0,48,0,0,4,0),
  (38,0,46,0,0,2,2),
  (38,0,46,0,0,2,3),
  (38,0,46,0,0,2,4),
  (38,0,46,0,0,3,1),
  (38,0,46,0,0,3,2),
  (38,0,46,0,0,4,0),
  (38,0,46,1,0,2,2),
  (38,1,47,2,0,2,3),
  (39,0,43,0,0,2,0),
  (40,2,44,4,0,0,4),
  (40,2,44,4,0,0,5),
  (40,2,44,4,0,0,6),
  (40,2,44,4,0,1,2),
  (40,2,44,4,0,1,3),
  (40,2,44,4,0,1,4),
  (40,2,44,4,0,2,0),
  (40,2,44,4,0,2,1),
  (40,2,44,4,0,2,2),
  (40,2,44,4,0,3,0)]

open Pigeonhole
def test (p c d : Nat) := (finList 11).all fun b => (finList 3).all fun z =>
  (finList 9).all fun h => (finList 17).all fun u =>
    decide (necessary p c d b z h u=true → (p,c,d,b.val,z.val,h.val,u.val)∈possibilities)
theorem recover (p c d : Nat) (pass : test p c d=true)
    (b : Fin 11) (z : Fin 3) (h : Fin 9) (u : Fin 17) :
    necessary p c d b z h u=true → (p,c,d,b.val,z.val,h.val,u.val)∈possibilities :=
  of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _
    (forall_fin_of_all _ pass b) z) h) u)
set_option maxRecDepth 16384
set_option maxHeartbeats 30000000
theorem sweep0 : test 35 0 52=true := by decide +kernel
theorem sweep1 : test 36 0 50=true := by decide +kernel
theorem sweep2 : test 36 0 51=true := by decide +kernel
theorem sweep3 : test 36 1 51=true := by decide +kernel
theorem sweep4 : test 36 1 52=true := by decide +kernel
theorem sweep5 : test 36 2 52=true := by decide +kernel
theorem sweep6 : test 37 0 48=true := by decide +kernel
theorem sweep7 : test 37 1 49=true := by decide +kernel
theorem sweep8 : test 37 2 50=true := by decide +kernel
theorem sweep9 : test 37 3 51=true := by decide +kernel
theorem sweep10 : test 38 0 46=true := by decide +kernel
theorem sweep11 : test 38 1 47=true := by decide +kernel
theorem sweep12 : test 38 2 48=true := by decide +kernel
theorem sweep13 : test 38 3 49=true := by decide +kernel
theorem sweep14 : test 39 0 43=true := by decide +kernel
theorem sweep15 : test 39 1 44=true := by decide +kernel
theorem sweep16 : test 40 2 43=true := by decide +kernel
theorem sweep17 : test 40 2 44=true := by decide +kernel
end Matmul4x4.Proofs.Cap448Profiles
end

section
namespace Matmul4x4.Proofs.Cap448FamilyGraph
open Classical Matmul4x4.Spec Algebra Pigeonhole CharacterRows CharacterIntersection
open TaggedAdjacency GlobalEndpointBudget

private theorem row_count (rs : List Row) (x : LinVec) :
    ((rs.map (fun r => (r.u,r.v))).filter
      (fun w : LinVec × LinVec => decide (w.1=x ∨ w.2=x))).length ≤
      ContractedEndpointBudget.degree rs x := by
  have count : ∀ xs : List Row, (tags xs x).length =
      ((xs.filter (fun r => decide (r.u=x))).length + (xs.filter (fun r => decide (r.v=x))).length) := by
    intro xs
    simp only [tags, star, occurrences, List.filter_append, List.length_map, List.length_append,
      List.filter_map, List.length_map, Function.comp_def, Bool.beq_eq_decide_eq]
  unfold ContractedEndpointBudget.degree
  rw [count]
  simp only [List.filter_map,List.length_map,Function.comp_def]
  induction rs with
  | nil => simp
  | cons r rs ih =>
    by_cases hu : r.u=x <;> by_cases hv : r.v=x <;> simp [hu,hv] at * <;> omega

private theorem rows_positive (rs : List Row) (x : LinVec) (used : ∃ r ∈ rs, r.u=x ∨ r.v=x) :
    0<ContractedEndpointBudget.degree rs x := by
  apply Nat.lt_of_lt_of_le _ (row_count rs x)
  obtain ⟨r,hr,hor⟩ := used
  exact List.length_pos_of_mem (List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨r,hr,rfl⟩,decide_eq_true hor⟩)

/-- The read-tier classification applies to any tagging of the original physical operands. -/
theorem graph_on_rows (p : Program) (hv : ValidMatmul4x4 p) (cost : p.cost≤448) (rs : List Row)
    (hp : rs.map (fun r => (r.u,r.v)) = FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs) :
    ∃ (ks : List LinVec) (c : Nat),
      ks.Nodup ∧
      (∀ r∈rs, r.u∈ks ∧ r.v∈ks) ∧
      (∀ k∈ks, 0<ContractedEndpointBudget.degree rs k) ∧
      c≤ContractedEndpointBudget.C rs ks ∧ Cap448FamilyCounts.Family rs.length c ks.length ∧
      ¬ Cap448FamilyProgram.Removed rs.length c ks.length ∧
      (c = 0 → Cap448FamilyProgram.ResidualSupply p rs.length ks.length) := by
  obtain ⟨freq,nd,degree,family,kept,supply⟩ := Cap448FamilyProgram.program_families_with_supply p hv cost
  obtain ⟨ks,unique,len,cover,used⟩ := SaturatedLeafRows.exact_cover rs Row.u Row.v
  refine ⟨ks,freq.length,unique,cover,fun k hk => rows_positive rs k (used k hk),?_,?_⟩
  · apply nd.length_le_of_subset
    intro k hk
    have hit := degree k hk
    rw [←hp] at hit
    have freq4 := Nat.le_trans hit (row_count rs k)
    apply List.mem_filter.mpr
    refine ⟨?_,decide_eq_true freq4⟩
    obtain ⟨w,hw⟩ := List.exists_mem_of_ne_nil (l := ((rs.map (fun r => (r.u,r.v))).filter
      (fun w : LinVec × LinVec => decide (w.1=k ∨ w.2=k)))) (by intro e; rw [e] at hit; contradiction)
    obtain ⟨hw,yes⟩ := List.mem_filter.mp hw
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
    rcases of_decide_eq_true yes with left|right
    · exact left ▸ (cover r hr).1
    · exact right ▸ (cover r hr).2
  · rw [←hp,SaturatedLeafRows.distinct_map_pairs,List.length_map,←len] at family kept supply
    exact ⟨family, kept, supply⟩

/-- All valid programs at cost at most 448 have an exact endpoint cover in an admitted family. -/
theorem program_graph (p : Program) (hv : ValidMatmul4x4 p) (cost : p.cost≤448) :
    ∃ (rs : List Row) (ks : List LinVec) (c : Nat),
      rs.map (fun r => (r.u,r.v)) = FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      ks.Nodup ∧ (∀ f, selected f rs=omegaMat4 (f16Mat f)) ∧
      (∀ r∈rs, r.u∈ks ∧ r.v∈ks) ∧
      (∀ k∈ks, 0<ContractedEndpointBudget.degree rs k) ∧
      c≤ContractedEndpointBudget.C rs ks ∧ Cap448FamilyCounts.Family rs.length c ks.length ∧
      ¬ Cap448FamilyProgram.Removed rs.length c ks.length ∧
      (c = 0 → Cap448FamilyProgram.ResidualSupply p rs.length ks.length) := by
  obtain ⟨_,_,_,m,n,run,col⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨rs,hp,he⟩ := expansion_exists _ (ExactProducts.spans_outputs p run col)
  obtain ⟨ks,c,nd,cover,used,hc,family,kept,supply⟩ := graph_on_rows p hv cost rs hp
  exact ⟨rs,ks,c,hp,nd,he,cover,used,hc,family,kept,supply⟩

end Matmul4x4.Proofs.Cap448FamilyGraph
end

section
namespace Matmul4x4.Proofs.PhysicalFrontierCuts
open Matmul4x4.Spec Pigeonhole Algebra CharacterRows CharacterIntersection TaggedAdjacency
open MajorLeafCatalogue MajorLeafCuts PhysicalMajorCuts
variable [DecidableEq LinVec]

theorem zero_active (rs : List Row) (ks : List LinVec) (nd : ks.Nodup) : active rs 0 ks=[] := by
  rw [active,GlobalEndpointBudget.active_filter ks _ nd]
  apply List.filter_eq_nil_iff.mpr
  intro x _
  have off : ∀ t : Fin 16, charBit 0 t=false := by decide
  simp [off]

theorem same_high (rs : List Row) (ks : List LinVec) (nd : ks.Nodup) :
    AllLeafFailures.high rs ks =
      GlobalEndpointBudget.major (fun f => (active rs f ks).length) := by
  apply List.filter_congr
  intro f _
  by_cases z : f=0
  · subst f; simp [zero_active rs ks nd]
  · have h : 0<f.val := Nat.pos_of_ne_zero (fun e => z (Fin.ext e))
    simp [h]

theorem same_near (rs : List Row) (ks : List LinVec) (nd : ks.Nodup) :
    AllLeafFailures.near rs ks =
      GlobalEndpointBudget.near (fun f => (active rs f ks).length) := by
  apply List.filter_congr
  intro f _
  by_cases z : f=0
  · subst f; simp [zero_active rs ks nd]
  · have h : 0<f.val := Nat.pos_of_ne_zero (fun e => z (Fin.ext e))
    simp [h]

/-- The two-, three-, and four-high restrictions on actual contracted program data.
The four-high disjunction expresses precisely the distinction between an annihilator
and a ten-character weighted cut on the degree-one/two stars. -/
theorem physical_cuts (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ x∈ks, 0<ContractedEndpointBudget.degree rs x) :
    let sz := fun f => (active rs f ks).length
    let H := (GlobalEndpointBudget.major sz).length
    let U := GlobalEndpointBudget.near sz
    let N := ContractedEndpointBudget.N rs ks
    let F := sumList (AllLeafFailures.misses rs ks) U
    (H=2 → 224≤7*N+4*F) ∧ (H=3 → 32≤N+F) ∧
    (H=4 → (32≤N+F) ∨
      (ContractedEndpointBudget.B rs ks=0 → U.length=0 → 320≤4*(ks.length-N)+9*N)) := by
  dsimp only
  rw [←same_high rs ks nd,←same_near rs ks nd]
  let m := actualMajor rs ks
  have size := actual_size rs ks
  have zero := actual_zero rs ks
  constructor
  · intro two
    obtain ⟨q,hq,ann,bound⟩ := two_cut m zero (size.trans two)
    exact two_from_mask rs ks nd he hk q hq ann bound
  constructor
  · intro three
    obtain ⟨f,hf,ann⟩ := three_cut m zero (size.trans three)
    exact one_from_point rs ks nd he hk f hf ann
  · intro four
    rcases four_cut m zero (size.trans four) with ⟨f,hf,ann⟩|⟨_,form⟩
    · exact Or.inl (one_from_point rs ks nd he hk f hf ann)
    · right
      intro hb hu
      exact weighted_budget rs ks nd he hk used hb hu (weighted (tags m)) form.1
        (weighted_nonzero _) (fun t ht => form.2.1 t ((actual_eligible rs ks t).2 ht)) form.2.2


end Matmul4x4.Proofs.PhysicalFrontierCuts
end

section
namespace Matmul4x4.Proofs.Cap448Profiles

private theorem project (p c d n b z h u f : Nat) (data : FiveFamilyCuts.Counts p c d n b z h u f) :
    necessary p c d b z h u = true := by
  obtain ⟨inc,freq,vis,upper,tight,low,two,three,four⟩ := data
  have bound : f ≤ capacity p c d b z h u := by
    dsimp only [capacity]
    split
    · rename_i eq
      by_cases pos : 0<u
      · have extra := tight eq pos
        omega
      · have zero : u=0 := by omega
        simp [zero] at upper ⊢
        exact upper
    · simpa using upper
  have hn : 2*p-d-b=n := by omega
  unfold necessary
  rw [hn]
  apply decide_eq_true
  exact ⟨by omega, freq, vis, Nat.le_trans low bound, fun hh => by have := two hh; omega,
    fun hh => by have := three hh; omega, four⟩

open Pigeonhole
theorem classify (p c d n b z h u f : Nat) (family : Cap448FamilyCounts.Family p c d)
    (data : FiveFamilyCuts.Counts p c d n b z h u f) : (p,c,d,b,z,h,u)∈possibilities := by
  have nec := project _ _ _ _ _ _ _ _ _ data
  have vis := data.visibility
  have freq := data.frequent
  rcases family with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · exact recover _ _ _ sweep0 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep1 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep2 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep3 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep4 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep5 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep6 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep7 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep8 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep9 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep10 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep11 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep12 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep13 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep14 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep15 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep16 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
  · exact recover _ _ _ sweep17 ⟨b,by omega⟩ ⟨z,by omega⟩ ⟨h,by omega⟩ ⟨u,by omega⟩ nec
end Matmul4x4.Proofs.Cap448Profiles
end

section
namespace Matmul4x4.Proofs.Cap448Physical
open Classical Matmul4x4.Spec Algebra Pigeonhole CharacterRows CharacterIntersection TaggedAdjacency

open ContractedEndpointBudget

def joinedProfiles : List Cap448Profiles.Profile :=
  [(37,0,48,0,0,4,0), (38,0,46,0,0,3,1), (38,0,46,0,0,3,2), (38,0,46,0,0,4,0)]

private def admits (q : Cap448Profiles.Profile) : Bool :=
  let (p,c,d,b,_,h,u) := q
  decide (¬ Cap448FamilyProgram.Removed p c d ∧
    (h=2 → 224+c≤6*(2*p-d-b)+b+4*((2+b)*u)))

private theorem replay :
    Cap448Profiles.possibilities.all (fun q => decide (admits q = true → q ∈ joinedProfiles)) = true := by
  decide

/-- Four projected states cover every valid program of cost at most 448.
Both endpoint multiplicities, all failures and all characters belong to one physical graph. -/
theorem physical_profiles (p : Program) (hv : ValidMatmul4x4 p) (cost : p.cost≤448) :
    ∃ (rs : List Row) (ks : List LinVec) (c : Nat),
      rs.map (fun r => (r.u,r.v)) = FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧ ks.Nodup ∧
      (∀ f, selected f rs=omegaMat4 (f16Mat f)) ∧ (∀ r∈rs, r.u∈ks ∧ r.v∈ks) ∧
      (∀ k∈ks,0<ContractedEndpointBudget.degree rs k) ∧ c≤ContractedEndpointBudget.C rs ks ∧
      (rs.length,c,ks.length,ContractedEndpointBudget.B rs ks,ContractedEndpointBudget.Z rs ks,
        (AllLeafFailures.high rs ks).length,(AllLeafFailures.near rs ks).length) ∈ joinedProfiles ∧
      (c = 0 → Cap448FamilyProgram.ResidualSupply p rs.length ks.length) := by
  obtain ⟨rs,ks,c,hp,nd,he,cover,used,hc,family,kept,supply⟩ := Cap448FamilyGraph.program_graph p hv cost
  refine ⟨rs,ks,c,hp,nd,he,cover,used,hc,?_,supply⟩
  obtain ⟨total,frequent,visibility,failures,tight,leaves⟩ :=
    ContractedEndpointBudget.leaf_profile rs ks nd he cover used c hc
  have masks := PhysicalFrontierCuts.physical_cuts rs ks nd he cover used
  dsimp only at masks
  rw [←PhysicalFrontierCuts.same_high rs ks nd,←PhysicalFrontierCuts.same_near rs ks nd] at masks
  let q : Cap448Profiles.Profile :=
    (rs.length,c,ks.length,B rs ks,Z rs ks,
      (AllLeafFailures.high rs ks).length,(AllLeafFailures.near rs ks).length)
  have census : q ∈ Cap448Profiles.possibilities := by
    apply Cap448Profiles.classify _ _ _ _ _ _ _ _ _ family
    refine ⟨total,frequent,visibility,failures,fun eq => (tight eq).2,leaves,masks.1,masks.2.1,?_⟩
    intro four empty zero
    rcases masks.2.2 four with a|b
    · apply Or.inl
      rw [empty,Nat.mul_zero] at failures
      omega
    · exact Or.inr (b zero empty)
  apply of_decide_eq_true (List.all_eq_true.mp replay q census)
  change decide _ = true
  apply decide_eq_true
  refine ⟨kept,?_⟩
  intro hh
  have cut := TwoMajorEndpointCut.cut_budget rs ks nd he cover used hh
  have n : 2*rs.length-ks.length-B rs ks = N rs ks := by omega
  rw [n]
  omega

#print axioms physical_profiles

end Matmul4x4.Proofs.Cap448Physical
end
