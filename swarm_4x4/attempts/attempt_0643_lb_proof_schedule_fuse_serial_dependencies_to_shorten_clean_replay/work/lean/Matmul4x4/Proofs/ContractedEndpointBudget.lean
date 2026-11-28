import Matmul4x4.Proofs.CharacterRows
import Matmul4x4.Proofs.PhysicalCharacterBudget

section
namespace Matmul4x4.Proofs.LocalBranch
open Pigeonhole CharacterRows

abbrev F := Fin 16
def plus (a b : F) : F := ⟨(a.val ^^^ b.val) % 16, Nat.mod_lt _ (by decide)⟩

private theorem table : (finList 16).all (fun a => (finList 16).all (fun b =>
    decide ((plus a b).val = 0 ↔ a=b) && (finList 16).all (fun t =>
    decide (charBit (plus a b) t = bxor (charBit a t) (charBit b t)))))=true := by
  set_option maxRecDepth 16384 in
  set_option maxHeartbeats 3000000 in decide

/-- A full-rank local tag list admits at most one character selecting every tag. -/
theorem unique_full (tags : List F) (rank : ∀ f : F, 0<f.val → tags.any (charBit f)=true)
    (a b : F) (ha : ∀ t∈tags, charBit a t=true) (hb : ∀ t∈tags, charBit b t=true) : a=b := by
  have test := forall_fin_of_all _ (forall_fin_of_all _ table a) b
  simp only [Bool.and_eq_true_iff] at test
  apply Classical.byContradiction
  intro ne
  have nz : 0<(plus a b).val := by
    have nq : (plus a b).val≠0 := fun h => ne ((of_decide_eq_true test.1).mp h)
    omega
  obtain ⟨t,ht,selected⟩ := List.any_eq_true.mp (rank _ nz)
  have same := of_decide_eq_true (forall_fin_of_all _ test.2 t)
  rw [ha t ht,hb t ht] at same
  rw [same] at selected
  contradiction

private theorem singleton_sum (a : F) (xs : List F) (nd : xs.Nodup) :
    sumList (fun f => if f=a then 1 else 0) xs ≤ 1 := by
  induction xs with
  | nil => simp [sumList]
  | cons f xs ih =>
    rw [sumList_cons]
    by_cases eq : f=a
    · subst f
      have hz := sumList_le (fun f : F => if f=a then 1 else 0) (fun _=>0) xs (by
        intro f hf
        have ne : f≠a := fun h => (List.nodup_cons.mp nd).1 (h ▸ hf)
        simp [ne])
      simp only [sumList_const,Nat.zero_mul] at hz
      simp only [ite_true]; omega
    · simp [eq,ih (List.nodup_cons.mp nd).2]

/-- For U distinct near characters, the local branch excess of four fully
independent incident tags is at most U+1. -/
theorem four_sum (tags near : List F) (four : tags.length=4) (nd : near.Nodup)
    (rank : ∀ f : F, 0<f.val → tags.any (charBit f)=true) :
    sumList (fun f => (tags.filter (charBit f)).length - 2) near ≤ near.length+1 := by
  let degree := fun f => (tags.filter (charBit f)).length
  have cap (f : F) : degree f ≤ 4 := by simpa [degree,four] using List.length_filter_le (charBit f) tags
  by_cases ex : ∃ a, degree a=4
  · obtain ⟨a,ha⟩ := ex
    have all_a := List.length_filter_eq_length_iff.mp (ha.trans four.symm)
    have bound := sumList_le (fun f => degree f - 2) (fun f => 1 + if f=a then 1 else 0) near (by
      intro f _
      by_cases e : f=a
      · subst f; simp [ha]
      · have lt : degree f ≠ 4 := fun h => e (unique_full tags rank _ _
            (List.length_filter_eq_length_iff.mp (h.trans four.symm)) all_a)
        have hc := cap f
        simp only [ite_eq_right e]; omega)
    rw [sumList_add,sumList_const,Nat.one_mul] at bound
    exact Nat.le_trans bound (Nat.add_le_add_left (singleton_sum a near nd) _)
  · have h := sumList_le (fun f => degree f - 2) (fun _=>1) near (by
      intro f _
      have ne : degree f ≠ 4 := fun h => ex ⟨f,h⟩
      have hc := cap f
      omega)
    rw [sumList_const,Nat.one_mul] at h
    exact Nat.le_trans h (by omega)

end Matmul4x4.Proofs.LocalBranch
end

section
namespace Matmul4x4.Proofs.EndpointStarBudget
open Pigeonhole CharacterRows
abbrev F := Fin 16

def cap : Nat → Nat
  | 0 => 0 | 1 => 8 | 2 => 12 | 3 => 14 | _+4 => 15

def weight (ts : List F) := sumList (fun f => b2n (ts.any (charBit f))) (finList 16)

private theorem single : (finList 16).all (fun a => decide (weight [a] ≤ 8)) = true := by decide
private theorem double : (finList 16).all (fun a => (finList 16).all (fun b =>
    decide (weight [a,b] ≤ 12))) = true := by decide
private theorem triple : (finList 16).all (fun a => (finList 16).all (fun b =>
    (finList 16).all (fun c => decide (weight [a,b,c] ≤ 14)))) = true := by
  set_option maxRecDepth 16384 in
  set_option maxHeartbeats 4000000 in decide

private theorem bit_zero (t : F) : charBit 0 t=false := of_decide_eq_true
  (forall_fin_of_all (fun a => decide (charBit 0 a=false)) (by decide) t)

private def nz (f : F) := if f=0 then 0 else 1

private theorem visibility_le (ts : List F) (f : F) : b2n (ts.any (charBit f)) ≤ nz f := by
  by_cases h : f=0
  · subst f
    have hz : ts.any (charBit 0) = false := List.any_eq_false.mpr (fun t _ => by simp [bit_zero])
    simp [nz,b2n,hz]
  · simp [nz,h,b2n]; split <;> decide

theorem weight_le (ts : List F) : weight ts ≤ cap ts.length := by
  rcases ts with _|⟨a,ts⟩
  · simp [weight,cap,b2n,sumList_const]
  rcases ts with _|⟨b,ts⟩
  · exact of_decide_eq_true (forall_fin_of_all _ single a)
  rcases ts with _|⟨c,ts⟩
  · exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ double a) b)
  rcases ts with _|⟨d,ts⟩
  · exact of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _
      (forall_fin_of_all _ triple a) b) c)
  exact Nat.le_trans (sumList_le _ _ _ (fun f _ => visibility_le (a::b::c::d::ts) f))
    (show sumList nz (finList 16) ≤ 15 by decide)

theorem point_eq {V : Type} (xs : List V) (p q : V → Nat)
    (hle : ∀ x∈xs, p x ≤ q x) (hs : sumList q xs ≤ sumList p xs) :
    ∀ x∈xs, p x=q x := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ha := hle a (.head _)
    have ht (x) (hx : x ∈ xs) := hle x (.tail _ hx)
    have hn := sumList_le _ _ xs ht
    simp only [sumList_cons] at hs
    intro x hx
    rcases List.mem_cons.mp hx with e|h
    · subst x; omega
    · exact ih ht (by omega) _ h

theorem all_visible (ts : List F) (h : 15 ≤ weight ts) (f : F) (hf : 0<f.val) :
    ts.any (charBit f)=true := by
  have en : sumList nz (finList 16)=15 := by decide
  have q := point_eq (finList 16) (fun f => b2n (ts.any (charBit f))) nz (fun t _ => visibility_le ts t)
    (by rw [en]; exact h) f (mem_finList _)
  have ne : f ≠ 0 := fun he => Nat.lt_irrefl 0 (by simpa only [he, Fin.val_zero] using hf)
  cases ht : ts.any (charBit f)
  · simp [nz,b2n,ne,ht] at q
  · rfl

theorem swap {V K : Type} (xs : List V) (ys : List K) (w : V → K → Nat) :
    sumList (fun x => sumList (w x) ys) xs = sumList (fun y => sumList (fun x => w x y) xs) ys := by
  induction xs with
  | nil => simp [sumList_const]
  | cons x xs ih => simp only [sumList_cons,sumList_add,ih]

/-- The maximum contribution of one physical endpoint to the U near characters. -/
def branchCap (tight : Bool) (u d : Nat) :=
  if tight && d==4 then min ((d-2)*u) (u+1) else (d-2)*u

theorem branches {V : Type} (ks : List V) (tags : V → List F) (near : List F)
    (nd : near.Nodup) (tight : Bool)
    (h : tight=true → sumList (fun k => cap (tags k).length) ks ≤ sumList (fun k => weight (tags k)) ks) :
    sumList (fun f => sumList (fun k => ((tags k).filter (charBit f)).length-2) ks) near ≤
      sumList (fun k => branchCap tight near.length (tags k).length) ks := by
  rw [swap near ks]
  apply sumList_le
  intro k hk
  have ordinary := sumList_le (fun f => ((tags k).filter (charBit f)).length-2)
    (fun _ => (tags k).length-2) near (fun f _ => Nat.sub_le_sub_right (List.length_filter_le _ _) 2)
  rw [sumList_const] at ordinary
  unfold branchCap
  split
  · rename_i branch
    obtain ⟨ht,hd⟩ := Bool.and_eq_true_iff.mp branch
    have d4 : (tags k).length = 4 := beq_iff_eq.mp hd
    have atcap := point_eq ks _ _ (fun x _ => weight_le (tags x)) (h ht) k hk
    have rk := all_visible (tags k) (by rw [atcap,d4]; decide)
    exact Nat.le_min.mpr ⟨ordinary,LocalBranch.four_sum _ _ d4 nd rk⟩
  · exact ordinary

end Matmul4x4.Proofs.EndpointStarBudget
end

section
namespace Matmul4x4.Proofs.GlobalEndpointBudget
open Pigeonhole Algebra CharacterRows CharacterIntersection TaggedAdjacency EndpointStarBudget
open PhysicalCharacterBudget
variable {V : Type} [DecidableEq V]

def star (x : V) (xs : List (V × F)) := (xs.filter (fun t => t.1==x)).map Prod.snd

private theorem star_drop (k x : V) (ne : x ≠ k) (xs : List (V × F)) :
    star x (xs.filter (fun o => !(o.1==k))) = star x xs := by
  unfold star
  rw [List.filter_filter]
  congr 1
  apply List.filter_congr
  intro a _
  by_cases he : a.1=x <;> simp [he,ne]

theorem active_filter (ks : List V) (xs : List (V × F)) (nd : ks.Nodup) (f : F) :
    CharacterCount.activeKeys charBit f ks xs = ks.filter (fun k => (star k xs).any (charBit f)) := by
  induction ks generalizing xs with
  | nil => rfl
  | cons k ks ih =>
    have hn := List.nodup_cons.mp nd
    let rest := xs.filter (fun o => !(o.1==k))
    have t := ih rest hn.2
    have eq : ks.filter (fun x => (star x rest).any (charBit f)) =
        ks.filter (fun x => (star x xs).any (charBit f)) := by
      apply List.filter_congr
      intro x hx
      rw [show star x rest=star x xs from star_drop k x (fun e => hn.1 (e ▸ hx)) xs]
    change (if (star k xs).any (charBit f) then k :: CharacterCount.activeKeys charBit f ks rest
      else CharacterCount.activeKeys charBit f ks rest) = _
    rw [t,eq]
    simp only [List.filter_cons]

omit [DecidableEq V] in
theorem count_indicator (xs : List V) (p : V → Bool) :
    sumList (fun x => b2n (p x)) xs = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumList_cons,ih]
    cases h : p x <;> simp [b2n,h,Nat.add_comm]

private theorem singleton_hit (ks : List V) (x : V) :
    sumList (fun k => b2n (x==k)) ks = ks.count x := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [sumList_cons,ih]
    by_cases h : x=k
    · subst x; simp [b2n,Nat.add_comm]
    · simp [b2n,h,Ne.symm h]

private theorem star_length (x : V) (xs : List (V × F)) :
    (star x xs).length = sumList (fun o => b2n (o.1==x)) xs := by
  simp [star,count_indicator]

theorem endpoint_total (ks : List V) (xs : List (V × F)) (nd : ks.Nodup)
    (cover : ∀ o∈xs, o.1∈ks) : sumList (fun x => (star x xs).length) ks = xs.length := by
  simp only [star_length,swap ks xs,singleton_hit]
  have eq := sumList_le (fun o : V × F => ks.count o.1) (fun _ => 1) xs (fun o ho =>
    Nat.le_of_eq (List.nodup_iff_count_of_mem.mp nd _ (cover o ho)))
  have rev := sumList_le (fun _ => 1) (fun o : V × F => ks.count o.1) xs (fun o ho =>
    Nat.le_of_eq (List.nodup_iff_count_of_mem.mp nd _ (cover o ho)).symm)
  simp only [sumList_const,Nat.one_mul] at eq rev
  omega

variable [DecidableEq LinVec]

def tags (rs : List Row) (x : LinVec) := star x (occurrences rs)

theorem degree_total (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks) :
    sumList (fun x => (tags rs x).length) ks = 2*rs.length := by
  have h := endpoint_total ks (occurrences rs) nd (by
    intro o ho
    rcases List.mem_append.mp ho with h|h
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h; exact (cover r hr).1
    · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h; exact (cover r hr).2)
  simpa [tags,occurrences,Nat.two_mul] using h

theorem incidence_total (ks : List LinVec) (rs : List Row) (nd : ks.Nodup) :
    sumList (fun f => (active rs f ks).length) (finList 16) =
      sumList (fun k => weight (tags rs k)) ks := by
  simp only [active, active_filter ks _ nd, ←count_indicator, weight, tags, swap (finList 16) ks]

def major (size : F → Nat) := (finList 16).filter (fun f => decide (34 ≤ size f))
def near (size : F → Nat) := (finList 16).filter (fun f => decide (size f=33))

omit [DecidableEq LinVec] in
theorem active_floor (size : F → Nat) (full : ∀ f, 0<f.val → 32 ≤ size f) :
    480 + 2*(major size).length + (near size).length ≤ sumList size (finList 16) := by
  let base := fun f : F => if f=0 then 0 else 32
  let high := fun f => b2n (decide (34 ≤ size f))
  let mid := fun f => b2n (decide (size f=33))
  have lower := sumList_le (fun f => (base f+(high f+high f))+mid f) size (finList 16) (by
    intro f _
    by_cases hz : f=0
    · subst f
      by_cases hm : 34 ≤ size 0 <;> by_cases hu : size 0=33 <;> simp [base,high,mid,b2n,hm,hu] <;> omega
    · have lo := full f (Nat.pos_of_ne_zero (fun h => hz (Fin.ext h)))
      by_cases hm : 34 ≤ size f <;> by_cases hu : size f=33 <;> simp [base,high,mid,b2n,hz,hm,hu] <;> omega)
  have hb : sumList base (finList 16)=480 := by decide
  simp only [sumList_add,hb,high,mid,count_indicator] at lower
  change 480 + 2*_ + _ ≤ _
  dsimp [major,near]
  omega

theorem local_saturation (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f)) (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (tight : let n := fun f => (active rs f ks).length
      sumList (fun k => cap (tags rs k).length) ks ≤ 480 + 2*(major n).length + (near n).length) :
    ∀ k∈ks, weight (tags rs k)=cap (tags rs k).length := by
  let n := fun f => (active rs f ks).length
  have full (f : F) (hf : 0<f.val) : 32 ≤ n f := by
    obtain ⟨_,hab,hba⟩ := f16Mat_invertible f hf
    apply invertible_mat4_imDim_32 hab hba
    intro i; rw [← he]; exact InverseLeaf.selected_iota _ _ _ (active_cover rs f ks cover) i
  have lower := active_floor n full
  have eq := incidence_total ks rs nd
  apply point_eq ks _ _ (fun k _ => weight_le _)
  exact Nat.le_trans tight (Nat.le_trans lower (Nat.le_of_eq eq))

end Matmul4x4.Proofs.GlobalEndpointBudget
end

section
namespace Matmul4x4.Proofs.GlobalEndpointBudget
open Matmul4x4.Spec Pigeonhole Algebra CharacterRows CharacterIntersection TaggedAdjacency EndpointStarBudget
open PhysicalCharacterBudget

private theorem sum_map {V K : Type} (xs : List V) (g : V → K) (w : K → Nat) :
    sumList w (xs.map g) = sumList (fun x => w (g x)) xs := by
  induction xs <;> simp [sumList, *]

private theorem sum_congr {V : Type} (xs : List V) (w y : V → Nat) (e : ∀ x∈xs,w x=y x) :
    sumList w xs = sumList y xs := Nat.le_antisymm
  (sumList_le w y xs (fun x h => Nat.le_of_eq (e x h))) (sumList_le y w xs (fun x h => Nat.le_of_eq (e x h).symm))

private theorem sum_get {V : Type} (xs : List V) (w : V → Nat) :
    sumList (fun i => w (xs.get i)) (finList xs.length)=sumList w xs := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.length_cons,finList,sumList_cons,sum_map]
    exact congrArg (w v + ·) ih

private theorem star_filtered {V : Type} [DecidableEq V] (x : V) (xs : List (V × F)) (f : F) :
    ((star x xs).filter (charBit f)).length =
      sumList (fun o => if charBit f o.2 then b2n (o.1==x) else 0) xs := by
  induction xs with
  | nil => rfl
  | cons o xs ih =>
    cases h : (o.1==x) <;> cases t : charBit f o.2 <;> simp [star,h,t,sumList,b2n,Nat.add_comm] at ih ⊢ <;> omega

variable [DecidableEq LinVec]

theorem selected_star (ks : List LinVec) (rs : List Row) (f : F) (x : LinVec) (hx : x∈ks) :
    selectedDegree ks f rs (index ks x hx) = ((tags rs x).filter (charBit f)).length := by
  simp only [tags,star_filtered,occurrences,sumList_append,sum_map,←sumList_add,selectedDegree]
  apply sum_congr
  intro r _
  simp only [position_index,Bool.beq_eq_decide_eq]
  cases charBit f r.tag <;> simp

private theorem filter_sum (ks : List LinVec) (rs : List Row) (f : F) :
    sumList (fun k => ((tags rs k).filter (charBit f)).length-2)
      (ks.filter (fun k => (tags rs k).any (charBit f))) =
    sumList (fun k => ((tags rs k).filter (charBit f)).length-2) ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    by_cases h : (tags rs k).any (charBit f)=true
    · simp [h,sumList,ih]
    · have no : ((tags rs k).filter (charBit f))=[] := List.filter_eq_nil_iff.mpr
          (List.any_eq_false.mp (Bool.eq_false_iff.mpr h))
      simp [h,no,sumList,ih]

theorem selected_total (ks : List LinVec) (rs : List Row) (nd : ks.Nodup) (f : F) :
    let as := active rs f ks
    sumList (fun i => selectedDegree as f rs i-2) (finList as.length) =
      sumList (fun k => ((tags rs k).filter (charBit f)).length-2) ks := by
  let as := active rs f ks
  have he : as=ks.filter (fun k => (tags rs k).any (charBit f)) := active_filter ks _ nd f
  have hnd : as.Nodup := he ▸ List.filter_sublist.nodup nd
  have eq (i : Fin as.length) : selectedDegree as f rs i = ((tags rs (as.get i)).filter (charBit f)).length := by
    have hmem : as.get i∈as := List.get_mem _ _
    have hn : index as (as.get i) hmem = i := Fin.ext (hnd.idxOf_getElem i i.isLt)
    have hs := selected_star as rs f (as.get i) hmem
    rw [hn] at hs
    exact hs
  change sumList (fun i => selectedDegree as f rs i-2) (finList as.length) = _
  simp only [eq]
  rw [sum_get as (fun k => ((tags rs k).filter (charBit f)).length-2),he]
  exact filter_sum ks rs f

/-- Summed raw branching across all characters having exactly 33 active endpoints,
with the tighter fourth-degree capacity whenever the physical incidence has zero spare. -/
theorem physical_branches (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f)) (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (tight : Bool) (ht : let n := fun f => (active rs f ks).length
      tight=true → sumList (fun k => cap (tags rs k).length) ks ≤ 480+2*(major n).length+(near n).length) :
    let n := fun f => (active rs f ks).length
    sumList (fun f => let as := active rs f ks
      sumList (fun i => selectedDegree as f rs i-2) (finList as.length)) (near n) ≤
      sumList (fun k => branchCap tight (near n).length (tags rs k).length) ks := by
  dsimp only
  simp only [selected_total ks rs nd]
  apply branches ks (tags rs) _ (List.filter_sublist.nodup (by decide)) tight
  intro h
  have eq := local_saturation ks rs nd he cover (ht h)
  exact sumList_le _ _ _ (fun k hk => Nat.le_of_eq (eq k hk).symm)

/-- Sum the physical near-character graph theorem over exactly the U near characters. -/
theorem failed_leaf_budget (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f)) (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (tight : Bool) (ht : let n := fun f => (active rs f ks).length
      tight=true → sumList (fun k => cap (tags rs k).length) ks ≤ 480+2*(major n).length+(near n).length)
    (failed : (f : F) → List (Fin (active rs f ks).length))
    (ndf : ∀ f, (failed f).Nodup) (miss : ∀ f, ∀ i∈failed f, MissedLeaf (active rs f ks) f rs i) :
    let n := fun f => (active rs f ks).length
    sumList (fun f => (failed f).length) (near n) ≤
      2*(near n).length + sumList (fun k => branchCap tight (near n).length (tags rs k).length) ks := by
  let n := fun f => (active rs f ks).length
  let U := near n
  let b := fun f => let as := active rs f ks
    sumList (fun i => selectedDegree as f rs i-2) (finList as.length)
  have physical := sumList_le (fun f => (failed f).length) (fun f => 2+b f) U (by
    intro f hf
    have len : n f=33 := of_decide_eq_true (List.mem_filter.mp hf).2
    have pos : 0<f.val := by
      by_cases z : f=0
      · subst f
        have clear : active rs 0 ks = [] := by
          rw [active,active_filter ks _ nd]
          apply List.filter_eq_nil_iff.mpr
          intro k _
          have off : ∀ t : F, charBit 0 t = false := by decide
          simp [off]
        change (active rs 0 ks).length=33 at len
        rw [clear] at len; contradiction
      · exact Nat.pos_of_ne_zero (fun h => z (Fin.ext h))
    exact physical_budget _ len f pos rs (he f) (active_cover rs f ks cover) _ (ndf f) (miss f))
  rw [sumList_add,sumList_const] at physical
  exact Nat.le_trans physical (Nat.add_le_add_left (physical_branches ks rs nd he cover tight ht) _)

def penalty (d : Nat) := 4+4*d-cap d

omit [DecidableEq LinVec] in
private theorem cap_penalty (d : Nat) : cap d + penalty d=4+4*d := by
  unfold penalty
  cases d with
  | zero => decide
  | succ d =>
    cases d with
    | zero => decide
    | succ d =>
      cases d with
      | zero => decide
      | succ d =>
        cases d with
        | zero => decide
        | succ d => simp only [cap]; omega

omit [DecidableEq LinVec] in
private theorem sum_scale {V : Type} (xs : List V) (k : Nat) (w : V → Nat) :
    sumList (fun x => k*w x) xs = k*sumList w xs := by
  induction xs <;> simp [sumList,Nat.mul_add, *]

def zeroLeaves (ks : List LinVec) (rs : List Row) := ks.filter (fun k => tags rs k == [0])

/-- Every zero-tag leaf consumes eight units of visibility slack. Every physical degree
profile pays the exact shortfall of its local ceiling relative to 4+4d. -/
theorem profile_floor (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f)) (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks) :
    let n := fun f => (active rs f ks).length
    480+2*(major n).length+(near n).length + 8*(zeroLeaves ks rs).length +
      sumList (fun k => penalty (tags rs k).length) ks ≤ 4*ks.length+8*rs.length := by
  let n := fun f => (active rs f ks).length
  have full (f : F) (hf : 0<f.val) : 32 ≤ n f := by
    obtain ⟨_,hab,hba⟩ := f16Mat_invertible f hf
    apply invertible_mat4_imDim_32 hab hba
    intro i; rw [←he]; exact InverseLeaf.selected_iota _ _ _ (active_cover rs f ks cover) i
  have floor := active_floor n full
  have ct := incidence_total ks rs nd
  have deg := degree_total ks rs nd cover
  let wt := fun k => weight (tags rs k)
  let zero := fun k => b2n (tags rs k == [0])
  let pay := fun k => penalty (tags rs k).length
  let degree := fun k => (tags rs k).length
  have bound := sumList_le (fun k => wt k + 8*zero k + pay k)
    (fun k => 4+4*degree k) ks (by
      intro k _
      have ce := cap_penalty (degree k)
      have ub := weight_le (tags rs k)
      dsimp only [wt,zero,pay,degree] at *
      by_cases h : tags rs k=[0]
      · rw [h] at *
        decide
      · simp only [beq_eq_false_iff_ne.mpr h, b2n, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
        omega)
  simp only [sumList_add,sumList_const,sum_scale] at bound
  have z : sumList zero ks=(zeroLeaves ks rs).length := count_indicator ks _
  change sumList n (finList 16) = sumList wt ks at ct
  change sumList degree ks = 2*rs.length at deg
  change 480+2*(major n).length+(near n).length+8*(zeroLeaves ks rs).length+sumList pay ks ≤ _
  omega

/-- The same physical tagged rows furnish the endpoint identity and both branch
budgets for every distinct covering direction list of a valid program. -/
theorem program_totals (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rs : List Row, rs.map (fun r => (r.u,r.v)) =
      FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      ∀ (ks : List LinVec), ks.Nodup → (∀ r∈rs,r.u∈ks ∧ r.v∈ks) →
      sumList (fun k => (tags rs k).length) ks = 2*rs.length ∧
      ∀ tight : Bool, (let n := fun f => (active rs f ks).length
        tight=true → sumList (fun k => cap (tags rs k).length) ks ≤ 480+2*(major n).length+(near n).length) →
        let n := fun f => (active rs f ks).length
        sumList (fun f => let as := active rs f ks
          sumList (fun i => selectedDegree as f rs i-2) (finList as.length)) (near n) ≤
          sumList (fun k => branchCap tight (near n).length (tags rs k).length) ks := by
  obtain ⟨_,_,_,m,c,hr,hc⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨rs,hp,he⟩ := expansion_exists _ (ExactProducts.spans_outputs p hr hc)
  exact ⟨rs,hp,fun ks nd cover => ⟨degree_total ks rs nd cover,physical_branches ks rs nd he cover⟩⟩

end Matmul4x4.Proofs.GlobalEndpointBudget
end

section
namespace Matmul4x4.Proofs.ContractedEndpointBudget
open Pigeonhole Algebra CharacterRows CharacterIntersection TaggedAdjacency EndpointStarBudget
open PhysicalCharacterBudget GlobalEndpointBudget

private theorem scale {V : Type} (xs : List V) (k : Nat) (w : V → Nat) :
    sumList (fun x => k*w x) xs = k*sumList w xs := by
  induction xs <;> simp [sumList,Nat.mul_add, *]

private theorem scale_right {V : Type} (xs : List V) (k : Nat) (w : V → Nat) :
    sumList (fun x => w x*k) xs = sumList w xs*k := by
  induction xs <;> simp [sumList,Nat.add_mul, *]

private def extra (d : Nat) := d-2
private def nonleaf (d : Nat) := b2n (decide (2 ≤ d))
private def big (d : Nat) := b2n (decide (4 ≤ d))
private def zero (ts : List F) := b2n (ts == [0])

private theorem numeric (d : Nat) : cap d + 2*extra d + big d ≤ 4+4*d := by
  match d with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k+4 => simp [cap,big,extra,b2n]; omega

private theorem local_budget (ts : List F) :
    weight ts+8*zero ts+2*extra ts.length+big ts.length ≤ 4+4*ts.length := by
  by_cases iszero : ts=[0]
  · subst ts; decide
  have w := weight_le ts
  have z : zero ts=0 := by simp [zero,b2n,iszero]
  have n := numeric ts.length
  rw [z]
  omega

private theorem locally_full (ts : List F) (large : 4≤ts.length)
    (eq : weight ts+8*zero ts+2*extra ts.length+big ts.length = 4+4*ts.length) :
    ts.length=4 ∧ weight ts=15 := by
  have z : zero ts=0 := by
    have ne : ts≠[0] := fun h => by simp [h] at large
    simp [zero,b2n,ne]
  have d : ts.length=(ts.length-4)+4 := by omega
  have w := weight_le ts
  have ce : cap ts.length=15 := (congrArg cap d).trans (by rfl)
  rw [ce] at w
  simp [z,extra,big,b2n,large] at eq
  omega

private theorem degree_parts (d : Nat) (h : 0<d) : 1+nonleaf d+extra d=d := by
  unfold nonleaf extra b2n
  by_cases he : 2≤d <;> simp [he] <;> omega

private theorem minimum_branch (d : Nat) : 2*big d ≤ extra d := by
  by_cases he : 4≤d <;> simp [big,extra,b2n,he] <;> omega

variable [DecidableEq LinVec]

def degree (rs : List Row) (k : LinVec) := (tags rs k).length
def B (rs : List Row) (ks : List LinVec) := sumList (fun k => extra (degree rs k)) ks
def N (rs : List Row) (ks : List LinVec) := (ks.filter (fun k => decide (2 ≤ degree rs k))).length
def C (rs : List Row) (ks : List LinVec) := (ks.filter (fun k => decide (4 ≤ degree rs k))).length
def Z (rs : List Row) (ks : List LinVec) := (zeroLeaves ks rs).length

private theorem failure_to_stars (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f)) (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (failed : (f : F) → List (Fin (active rs f ks).length))
    (ndf : ∀ f, (failed f).Nodup) (miss : ∀ f, ∀ i∈failed f, MissedLeaf (active rs f ks) f rs i) :
    let u := near (fun f => (active rs f ks).length)
    sumList (fun f => (failed f).length) u ≤ 2*u.length +
      sumList (fun k => sumList (fun f => ((tags rs k).filter (charBit f)).length-2) u) ks := by
  let u := near (fun f => (active rs f ks).length)
  let b := fun f => sumList (fun k => ((tags rs k).filter (charBit f)).length-2) ks
  have h := sumList_le (fun f => (failed f).length) (fun f => 2+b f) u (by
    intro f hf
    have len : (active rs f ks).length=33 := of_decide_eq_true (List.mem_filter.mp hf).2
    have pos : 0<f.val := by
      by_cases z : f=0
      · subst f
        have clear : active rs 0 ks = [] := by
          rw [active,active_filter ks _ nd]
          apply List.filter_eq_nil_iff.mpr
          intro k _
          have off : ∀ t : F, charBit 0 t = false := by decide
          simp [off]
        rw [clear] at len; contradiction
      · exact Nat.pos_of_ne_zero (fun h => z (Fin.ext h))
    have actual := physical_budget _ len f pos rs (he f) (active_cover rs f ks cover) _ (ndf f) (miss f)
    simpa only [selected_total ks rs nd] using actual)
  rw [sumList_add,sumList_const] at h
  simpa only [b,swap u ks] using h

/-- Contract the exact physical degree profile to the scalars used by the finite
frontier. c can be any certified lower bound on the number of frequent directions. -/
theorem profile_of_capacity (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f)) (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ k∈ks, 0<degree rs k) (c : Nat) (hc : c≤C rs ks)
    (failCount : Nat)
    (counted : let u := near (fun f => (active rs f ks).length)
      failCount ≤ 2*u.length + sumList (fun k => sumList
        (fun f => ((tags rs k).filter (charBit f)).length-2) u) ks) :
    let size := fun f => (active rs f ks).length
    let H := (major size).length
    let U := (near size).length
    let Fails := failCount
    let spent := 480+2*H+U+2*B rs ks+c+8*Z rs ks
    ks.length+N rs ks+B rs ks=2*rs.length ∧ 2*c≤B rs ks ∧
    spent≤4*ks.length+8*rs.length ∧ Fails≤(2+B rs ks)*U ∧
    (spent=4*ks.length+8*rs.length →
      (∀ k∈ks, 4≤degree rs k → degree rs k=4 ∧ weight (tags rs k)=15) ∧
      (0<U → Fails+c*(U-1)≤(2+B rs ks)*U)) := by
  let size := fun f => (active rs f ks).length
  let u := near size
  let h := (major size).length
  let full := fun k => weight (tags rs k)
  let z := fun k => zero (tags rs k)
  let w := degree rs
  let b := fun k => extra (w k)
  let large := fun k => big (w k)
  let middle := fun k => nonleaf (w k)
  let lo := fun k => full k+8*z k+2*b k+large k
  let hi := fun k => 4+4*w k
  let br := fun k => sumList (fun f => ((tags rs k).filter (charBit f)).length-2) u
  have e1 : sumList w ks=2*rs.length := degree_total ks rs nd cover
  have en : sumList middle ks=N rs ks := count_indicator _ _
  have ec : sumList large ks=C rs ks := count_indicator _ _
  have ez : sumList z ks=Z rs ks := count_indicator _ _
  have eb : sumList b ks=B rs ks := rfl
  have summing {p q : LinVec → Nat} (le : ∀ k∈ks,p k≤q k) := sumList_le p q ks le
  have partition : sumList (fun k => (1+middle k)+b k) ks = sumList w ks := Nat.le_antisymm
    (summing fun k hk => Nat.le_of_eq (degree_parts _ (used k hk)))
    (summing fun k hk => Nat.le_of_eq (degree_parts _ (used k hk)).symm)
  simp only [sumList_add,sumList_const,Nat.one_mul,en,eb,e1] at partition
  have minb := summing (p:=fun k => 2*large k) (q:=b) (fun k _ => minimum_branch (w k))
  rw [scale,ec,eb] at minb
  have inc : sumList size (finList 16) = sumList full ks := incidence_total ks rs nd
  have act (f : F) (hf : 0<f.val) : 32 ≤ size f := by
    obtain ⟨_,hab,hba⟩ := f16Mat_invertible f hf
    apply invertible_mat4_imDim_32 hab hba
    intro i; rw [←he]; exact InverseLeaf.selected_iota _ _ _ (active_cover rs f ks cover) i
  have needed : 480+2*h+u.length≤sumList full ks := Nat.le_trans (active_floor size act) (Nat.le_of_eq inc)
  have point (k : LinVec) (_ : k∈ks) : lo k≤hi k := local_budget (tags rs k)
  have cones := summing point
  have elo : sumList lo ks=sumList full ks + 8*Z rs ks + 2*B rs ks + C rs ks := by
    simp only [lo,sumList_add,scale,ez,eb,ec]
  have ehi : sumList hi ks=4*ks.length+8*rs.length := by
    simp only [hi,sumList_add,sumList_const,scale,e1]; omega
  have failures : failCount ≤ 2*u.length+sumList br ks := counted
  have per (k : LinVec) : br k ≤ b k*u.length := by
    have hh := sumList_le (fun f => ((tags rs k).filter (charBit f)).length-2)
      (fun _ => b k) u (fun f _ => Nat.sub_le_sub_right (List.length_filter_le _ _) 2)
    simpa only [sumList_const] using hh
  have coarse := summing (q:=fun k => b k*u.length) (fun k _ => per k)
  rw [scale_right,eb] at coarse
  change _ ∧ _ ∧ 480+2*h+u.length+2*B rs ks+c+8*Z rs ks ≤ _ ∧
    failCount ≤ (2+B rs ks)*u.length ∧
    (480+2*h+u.length+2*B rs ks+c+8*Z rs ks=_ → _ ∧
      (0<u.length → failCount + c*(u.length-1) ≤ (2+B rs ks)*u.length))
  refine ⟨partition,by omega,by omega,by rw [Nat.add_mul]; omega,?_⟩
  intro equality
  have ranks (k) (hk : k∈ks) (hl : 4≤w k) : w k=4 ∧ full k=15 := locally_full _ hl
    (point_eq ks lo hi point (by omega) k hk)
  refine ⟨ranks,?_⟩
  intro positive
  have fine := summing (p:=fun k => br k+large k*(u.length-1)) (q:=fun k => b k*u.length) (by
    intro k hk
    by_cases hl : 4≤w k
    · obtain ⟨hd,hr⟩ := ranks k hk hl
      have rk := LocalBranch.four_sum (tags rs k) u hd (List.filter_sublist.nodup (by decide))
        (all_visible _ (Nat.le_of_eq hr.symm))
      have b2 : b k=2 := by simp [b,extra,hd]
      have one : large k=1 := by simp [large,big,b2n,hl]
      change br k≤u.length+1 at rk
      rw [b2,one]; omega
    · have off : large k=0 := by simp [large,big,b2n,hl]
      simpa [off] using per k)
  rw [sumList_add,scale_right,scale_right,eb,ec] at fine
  have ch := Nat.mul_le_mul_right (u.length-1) hc
  rw [Nat.add_mul]; omega

theorem profile (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f)) (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (used : ∀ k∈ks, 0<degree rs k) (c : Nat) (hc : c≤C rs ks)
    (failed : (f : F) → List (Fin (active rs f ks).length))
    (ndf : ∀ f, (failed f).Nodup) (miss : ∀ f, ∀ i∈failed f, MissedLeaf (active rs f ks) f rs i) :
    let size := fun f => (active rs f ks).length
    let H := (major size).length
    let U := (near size).length
    let Fails := sumList (fun f => (failed f).length) (near size)
    let spent := 480+2*H+U+2*B rs ks+c+8*Z rs ks
    ks.length+N rs ks+B rs ks=2*rs.length ∧ 2*c≤B rs ks ∧
    spent≤4*ks.length+8*rs.length ∧ Fails≤(2+B rs ks)*U ∧
    (spent=4*ks.length+8*rs.length →
      (∀ k∈ks, 4≤degree rs k → degree rs k=4 ∧ weight (tags rs k)=15) ∧
      (0<U → Fails+c*(U-1)≤(2+B rs ks)*U)) := by
  exact profile_of_capacity ks rs nd he cover used c hc _
    (failure_to_stars ks rs nd he cover failed ndf miss)

end Matmul4x4.Proofs.ContractedEndpointBudget
end
