import Matmul4x4.Proofs.GlobalEndpointBudget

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
