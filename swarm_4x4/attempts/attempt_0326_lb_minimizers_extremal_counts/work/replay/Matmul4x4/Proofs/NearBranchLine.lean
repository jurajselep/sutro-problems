import Matmul4x4.Proofs.PhysicalBranchTotals

namespace Matmul4x4.Proofs.NearBranchLine
open Matmul4x4.Spec Algebra Pigeonhole CharacterRows CharacterIntersection
open TaggedAdjacency EndpointStarBudget GlobalEndpointBudget PhysicalCharacterBudget

private theorem xor_table : (finList 16).all (fun a => (finList 16).all (fun b =>
    (finList 16).all (fun t =>
      decide (charBit (LocalBranch.plus a b) t = bxor (charBit a t) (charBit b t))))) = true := by
  set_option maxRecDepth 16384 in
  set_option maxHeartbeats 3000000 in decide

private theorem xor_bit (a b t : F) :
    charBit (LocalBranch.plus a b) t = bxor (charBit a t) (charBit b t) :=
  of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _
    (forall_fin_of_all _ xor_table a) b) t)

def selectedCount (ts : List F) (f : F) := (ts.filter (charBit f)).length

private theorem count_cons (t : F) (ts : List F) (f : F) :
    selectedCount (t::ts) f = b2n (charBit f t) + selectedCount ts f := by
  cases h : charBit f t <;> simp [selectedCount, h, b2n, Nat.add_comm]

private theorem line_degree (ts : List F) (a b : F) :
    selectedCount ts a + selectedCount ts b + selectedCount ts (LocalBranch.plus a b) ≤
      2*ts.length := by
  induction ts with
  | nil => simp [selectedCount]
  | cons t ts ih =>
    simp only [count_cons, List.length_cons, xor_bit]
    cases charBit a t <;> cases charBit b t <;> simp [b2n, Pigeonhole.bxor] <;> omega

/-- The sharper common-mask bound on an XOR line of three near characters. -/
theorem four_line (ts : List F) (four : ts.length=4)
    (rank : ∀ f : F, 0<f.val → ts.any (charBit f)=true)
    (a b : F) (nd : [a,b,LocalBranch.plus a b].Nodup) :
    sumList (fun f => selectedCount ts f - 2) [a,b,LocalBranch.plus a b] ≤ 3 := by
  let c := LocalBranch.plus a b
  have na : a ≠ b := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
  have nb : a ≠ c := fun e => (List.nodup_cons.mp nd).1 (
    List.mem_cons_of_mem _ (List.mem_cons.mpr (Or.inl e)))
  have nc : b ≠ c := fun e => (List.nodup_cons.mp (List.nodup_cons.mp nd).2).1 (
    List.mem_cons.mpr (Or.inl e))
  have uniq (f g : F) (hf : selectedCount ts f = 4) (hg : selectedCount ts g = 4) : f=g :=
    LocalBranch.unique_full ts rank f g (List.length_filter_eq_length_iff.mp (hf.trans four.symm))
      (List.length_filter_eq_length_iff.mp (hg.trans four.symm))
  have cap (f : F) : selectedCount ts f ≤ 4 := by
    simpa only [selectedCount,four] using List.length_filter_le (charBit f) ts
  have line := line_degree ts a b
  change selectedCount ts a + selectedCount ts b + selectedCount ts c ≤ 2*ts.length at line
  rw [four] at line
  simp only [sumList_cons, sumList_nil, Nat.add_zero]
  change (selectedCount ts a-2) + ((selectedCount ts b-2) + (selectedCount ts c-2)) ≤ 3
  have ca := cap a
  have cb := cap b
  have cc := cap c
  by_cases ea : selectedCount ts a = 4
  · have eb : selectedCount ts b ≠ 4 := fun h => na (uniq _ _ ea h)
    have ec : selectedCount ts c ≠ 4 := fun h => nb (uniq _ _ ea h)
    omega
  · by_cases eb : selectedCount ts b = 4
    · have ec : selectedCount ts c ≠ 4 := fun h => nc (uniq _ _ eb h)
      omega
    · omega

private def word (ts : List F) (f : F) := ts.map (charBit f)

private theorem word_injective (ts : List F)
    (rank : ∀ f : F, 0<f.val → ts.any (charBit f)=true)
    (a b : F) (eq : word ts a = word ts b) : a=b := by
  apply Classical.byContradiction
  intro ne
  have check : (finList 16).all (fun x => (finList 16).all (fun y =>
      decide ((LocalBranch.plus x y).val = 0 ↔ x=y))) = true := by decide
  have test := of_decide_eq_true (forall_fin_of_all _ (forall_fin_of_all _ check a) b)
  have pos : 0 < (LocalBranch.plus a b).val :=
    Nat.pos_of_ne_zero (fun z => ne (test.mp z))
  obtain ⟨t,ht,hsel⟩ := List.any_eq_true.mp (rank _ pos)
  have ht' := List.map_inj_left.mp eq t ht
  rw [xor_bit, ht', bxor_self] at hsel
  contradiction

private theorem word_count (ts : List F) (f : F) :
    ((word ts f).filter id).length = selectedCount ts f := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases ht : charBit f t <;> simp [word,selectedCount,ht] at * <;> exact ih

private def positiveWords : List (List Bool) :=
  [[true,true,true,true], [false,true,true,true], [true,false,true,true],
    [true,true,false,true], [true,true,true,false]]

private theorem word_positive {bs : List Bool} (len : bs.length=4)
    (hi : 3 ≤ (bs.filter id).length) : bs ∈ positiveWords := by
  match bs with
  | [a,b,c,d] =>
    cases a <;> cases b <;> cases c <;> cases d <;> revert hi <;> decide
  | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at len

private theorem indicator_cap (ts fs : List F)
    (rank : ∀ f : F, 0<f.val → ts.any (charBit f)=true) (nd : fs.Nodup)
    (p : F → Bool) (ws : List (List Bool)) (sub : ∀ f, p f=true → word ts f ∈ ws) :
    sumList (fun f => b2n (p f)) fs ≤ ws.length := by
  rw [count_indicator]
  let xs := fs.filter p
  have nx : xs.Nodup := List.filter_sublist.nodup nd
  have nm : (xs.map (word ts)).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact nx.imp (fun ne eq => ne (word_injective ts rank _ _ eq))
  have short := nm.length_le_of_subset (l₂ := ws) (by
    intro x hx
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hx
    exact sub _ (List.mem_filter.mp hf).2)
  simpa only [List.length_map] using short

/-- At full local rank, five possible positive selection words give at most six units. -/
theorem four_absolute (ts fs : List F) (four : ts.length=4) (nd : fs.Nodup)
    (rank : ∀ f : F, 0<f.val → ts.any (charBit f)=true) :
    sumList (fun f => selectedCount ts f-2) fs ≤ 6 := by
  let hit := fun f => decide (3 ≤ selectedCount ts f)
  let full := fun f => decide (selectedCount ts f=4)
  have hh := indicator_cap ts fs rank nd hit positiveWords (by
    intro f hf
    exact word_positive ((List.length_map _).trans four)
      (by rw [word_count]; exact of_decide_eq_true hf))
  have hf := indicator_cap ts fs rank nd full [[true,true,true,true]] (by
    intro f h
    have count := (word_count ts f).trans (of_decide_eq_true h)
    have len : (word ts f).length=4 := (List.length_map _).trans four
    have a := List.length_filter_eq_length_iff.mp (count.trans len.symm)
    have eq := List.eq_replicate_of_mem (l := word ts f) (a := true) (fun b hb => a b hb)
    simp [len] at eq
    exact List.mem_singleton.mpr eq)
  have sum := sumList_le (fun f => selectedCount ts f-2) (fun f => b2n (hit f) + b2n (full f)) fs (by
    intro f _
    have cap : selectedCount ts f ≤ 4 := Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq four)
    by_cases a : 3 ≤ selectedCount ts f <;> by_cases b : selectedCount ts f=4 <;>
      simp [hit,full,b2n,a,b] <;> omega)
  rw [sumList_add] at sum
  change _ ≤ 5 at hh
  change _ ≤ 1 at hf
  omega

/-- A common list of near characters yields the same line test for every star. -/
def capacity (ts fs : List F) : Nat :=
  if ts.length = 4 ∧ 15 ≤ weight ts then
    if ∃ a b : F, fs = [a,b,LocalBranch.plus a b] then 3
    else min ((ts.length-2)*fs.length) (min (fs.length+1) 6)
  else (ts.length-2)*fs.length

theorem sum_le_capacity (ts fs : List F) (nd : fs.Nodup) :
    sumList (fun f => selectedCount ts f-2) fs ≤ capacity ts fs := by
  have ordinary := sumList_le (fun f => selectedCount ts f-2)
    (fun _ => ts.length-2) fs
    (fun f _ => Nat.sub_le_sub_right (List.length_filter_le (charBit f) ts) 2)
  rw [sumList_const] at ordinary
  unfold capacity
  split
  · rename_i full
    have rank := all_visible ts full.2
    split
    · rename_i line
      obtain ⟨a,b,rfl⟩ := line
      exact four_line ts full.1 rank a b nd
    · exact Nat.le_min.mpr ⟨ordinary, Nat.le_min.mpr
        ⟨LocalBranch.four_sum ts fs full.1 nd rank, four_absolute ts fs full.1 nd rank⟩⟩
  · exact ordinary

variable [DecidableEq LinVec]

/-- The near set and local star are computed from the same actual product rows. -/
theorem physical_vertex (ks : List LinVec) (rs : List Row) (k : LinVec) (hk : k ∈ ks) :
    let fs := near (fun f => (active rs f ks).length)
    sumList (fun f => selectedDegree ks f rs (index ks k hk)-2) fs ≤ capacity (tags rs k) fs := by
  simp only [selected_star]
  exact sum_le_capacity _ _ (List.filter_sublist.nodup (by decide))

/-- For all size-33 characters combined, use the common near list to cap
the branch budget of the actual tagged physical graph. -/
theorem physical_failures (ks : List LinVec) (rs : List Row) (nd : ks.Nodup)
    (he : ∀ f, selected f rs = omegaMat4 (f16Mat f)) (cover : ∀ r∈rs, r.u∈ks ∧ r.v∈ks)
    (failed : (f : F) → List (Fin (active rs f ks).length))
    (ndf : ∀ f, (failed f).Nodup) (miss : ∀ f, ∀ i∈failed f, MissedLeaf (active rs f ks) f rs i) :
    let fs := near (fun f => (active rs f ks).length)
    sumList (fun f => (failed f).length) fs ≤
      2*fs.length + sumList (fun k => capacity (tags rs k) fs) ks := by
  let fs := near (fun f => (active rs f ks).length)
  let branch := fun f => sumList (fun k => selectedCount (tags rs k) f-2) ks
  have counted := sumList_le (fun f => (failed f).length) (fun f => 2+branch f) fs (by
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
        rw [clear] at len
        contradiction
      · exact Nat.pos_of_ne_zero (fun h => z (Fin.ext h))
    simpa only [branch,selectedCount,selected_total ks rs nd] using
      physical_budget _ len f pos rs (he f) (active_cover rs f ks cover) _ (ndf f) (miss f))
  rw [sumList_add,sumList_const] at counted
  change _ ≤ 2*fs.length +
    sumList (fun f => sumList (fun k => selectedCount (tags rs k) f-2) ks) fs at counted
  rw [swap fs ks] at counted
  exact Nat.le_trans counted (Nat.add_le_add_left (sumList_le _ _ _ (fun k _ =>
    sum_le_capacity (tags rs k) fs (List.filter_sublist.nodup (by decide)))) _)

/-- Every valid program has one tagging of its exact physical products to which
the common near-list branching and failed-leaf bounds apply. -/
theorem program_budget (p : Program) (hv : ValidMatmul4x4 p) :
    ∃ rs : List Row, rs.map (fun r => (r.u,r.v)) =
      FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
    ∀ (ks : List LinVec), ks.Nodup → (∀ r∈rs,r.u∈ks ∧ r.v∈ks) →
      let fs := near (fun f => (active rs f ks).length)
      (∀ k (hk : k ∈ ks),
        sumList (fun f => selectedDegree ks f rs (index ks k hk)-2) fs ≤ capacity (tags rs k) fs) ∧
      ∀ (failed : (f : F) → List (Fin (active rs f ks).length)),
        (∀ f, (failed f).Nodup) → (∀ f, ∀ i∈failed f, MissedLeaf (active rs f ks) f rs i) →
        sumList (fun f => (failed f).length) fs ≤
          2*fs.length + sumList (fun k => capacity (tags rs k) fs) ks := by
  obtain ⟨_,_,_,m,c,hr,hc⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨rs,hp,he⟩ := expansion_exists _ (ExactProducts.spans_outputs p hr hc)
  exact ⟨rs,hp,fun ks nd cover =>
    ⟨physical_vertex ks rs, physical_failures ks rs nd he cover⟩⟩

end Matmul4x4.Proofs.NearBranchLine
