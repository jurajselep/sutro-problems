import Matmul4x4.Proofs.PhysicalCharacterBudget
import Matmul4x4.Proofs.InversePairingCharacter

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

theorem program_double_count (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rs : List Row, rs.map (fun r => (r.u,r.v)) =
      FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      (∀ f, selected f rs=omegaMat4 (f16Mat f)) ∧
      ∀ ks : List LinVec, (∀ r∈rs, r.u∈ks ∧ r.v∈ks) →
        (leaves rs ks).length * (2-(high rs ks).length) ≤ sumList (misses rs ks) (near rs ks) ∧
        sumList (misses rs ks) (near rs ks) ≤ sumList (capacity rs ks) (near rs ks) := by
  obtain ⟨_,_,_,m,c,hr,hc⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨rs,hp,he⟩ := expansion_exists _ (ExactProducts.spans_outputs p hr hc)
  exact ⟨rs,hp,he,fun ks hk => double_count rs ks he hk⟩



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
