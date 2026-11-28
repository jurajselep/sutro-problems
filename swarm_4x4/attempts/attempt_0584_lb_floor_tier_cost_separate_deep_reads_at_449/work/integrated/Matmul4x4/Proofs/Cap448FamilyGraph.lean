import Matmul4x4.Proofs.Cap448FamilyProgram
import Matmul4x4.Proofs.ContractedEndpointBudget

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
theorem shallow_graph_on_rows (p : Program) (hv : ValidMatmul4x4 p) (budget : Cap448FamilyProgram.shallow p≤387) (rs : List Row)
    (hp : rs.map (fun r => (r.u,r.v)) = FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs) :
    ∃ (ks : List LinVec) (c : Nat),
      ks.Nodup ∧
      (∀ r∈rs, r.u∈ks ∧ r.v∈ks) ∧
      (∀ k∈ks, 0<ContractedEndpointBudget.degree rs k) ∧
      c≤ContractedEndpointBudget.C rs ks ∧ Cap448FamilyCounts.Family rs.length c ks.length ∧
      ¬ Cap448FamilyProgram.Removed rs.length c ks.length ∧
      (p.cost≤448 → c = 0 → Cap448FamilyProgram.ResidualSupply p rs.length ks.length) := by
  obtain ⟨freq,nd,degree,family,kept,supply⟩ := Cap448FamilyProgram.families_of_shallow p hv budget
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
theorem shallow_program_graph (p : Program) (hv : ValidMatmul4x4 p) (budget : Cap448FamilyProgram.shallow p≤387) :
    ∃ (rs : List Row) (ks : List LinVec) (c : Nat),
      rs.map (fun r => (r.u,r.v)) = FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      ks.Nodup ∧ (∀ f, selected f rs=omegaMat4 (f16Mat f)) ∧
      (∀ r∈rs, r.u∈ks ∧ r.v∈ks) ∧
      (∀ k∈ks, 0<ContractedEndpointBudget.degree rs k) ∧
      c≤ContractedEndpointBudget.C rs ks ∧ Cap448FamilyCounts.Family rs.length c ks.length ∧
      ¬ Cap448FamilyProgram.Removed rs.length c ks.length ∧
      (p.cost≤448 → c = 0 → Cap448FamilyProgram.ResidualSupply p rs.length ks.length) := by
  obtain ⟨_,_,_,m,n,run,col⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨rs,hp,he⟩ := expansion_exists _ (ExactProducts.spans_outputs p run col)
  obtain ⟨ks,c,nd,cover,used,hc,family,kept,supply⟩ := shallow_graph_on_rows p hv budget rs hp
  exact ⟨rs,ks,c,hp,nd,he,cover,used,hc,family,kept,supply⟩

theorem graph_on_rows (p : Program) (hv : ValidMatmul4x4 p) (cost : p.cost≤448) (rs : List Row)
    (hp : rs.map (fun r => (r.u,r.v)) = FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs) :
    ∃ (ks : List LinVec) (c : Nat),
      ks.Nodup ∧
      (∀ r∈rs, r.u∈ks ∧ r.v∈ks) ∧
      (∀ k∈ks, 0<ContractedEndpointBudget.degree rs k) ∧
      c≤ContractedEndpointBudget.C rs ks ∧ Cap448FamilyCounts.Family rs.length c ks.length ∧
      ¬ Cap448FamilyProgram.Removed rs.length c ks.length ∧
      (c = 0 → Cap448FamilyProgram.ResidualSupply p rs.length ks.length) := by
  obtain ⟨ks,c,nd,cover,used,counts,family,kept,supply⟩ :=
    shallow_graph_on_rows p hv (Cap448FamilyProgram.shallow_of_cost p hv cost) rs hp
  exact ⟨ks,c,nd,cover,used,counts,family,kept,supply cost⟩

theorem program_graph (p : Program) (hv : ValidMatmul4x4 p) (cost : p.cost≤448) :
    ∃ (rs : List Row) (ks : List LinVec) (c : Nat),
      rs.map (fun r => (r.u,r.v)) = FourUse.collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs ∧
      ks.Nodup ∧ (∀ f, selected f rs=omegaMat4 (f16Mat f)) ∧
      (∀ r∈rs, r.u∈ks ∧ r.v∈ks) ∧
      (∀ k∈ks, 0<ContractedEndpointBudget.degree rs k) ∧
      c≤ContractedEndpointBudget.C rs ks ∧ Cap448FamilyCounts.Family rs.length c ks.length ∧
      ¬ Cap448FamilyProgram.Removed rs.length c ks.length ∧
      (c = 0 → Cap448FamilyProgram.ResidualSupply p rs.length ks.length) := by
  obtain ⟨rs,ks,c,hp,nd,he,cover,used,counts,family,kept,supply⟩ :=
    shallow_program_graph p hv (Cap448FamilyProgram.shallow_of_cost p hv cost)
  exact ⟨rs,ks,c,hp,nd,he,cover,used,counts,family,kept,supply cost⟩

end Matmul4x4.Proofs.Cap448FamilyGraph
