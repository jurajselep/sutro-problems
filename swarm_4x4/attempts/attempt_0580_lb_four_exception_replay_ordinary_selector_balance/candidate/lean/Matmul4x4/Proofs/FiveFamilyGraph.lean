import Matmul4x4.Proofs.FiveFamilyProgram
import Matmul4x4.Proofs.ContractedEndpointBudget

namespace Matmul4x4.Proofs.FiveFamilyGraph
open Classical Matmul4x4.Spec Algebra Pigeonhole CharacterRows CharacterIntersection
open TaggedAdjacency GlobalEndpointBudget TierDecomp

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

/-- Every program within the adjusted tier budget realizes one of the five families on
the same tagged products that represent all fifteen multiplication matrices. -/
theorem program_graph (p : Program) (hv : ValidMatmul4x4 p) 
    (cost : p.cost + 10 ≤ 447 + opsReadsAbove 25 p + exitReadsAbove 25 p) :
    ∃ (rs : List Row) (ks : List LinVec) (c : Nat),
      ks.Nodup ∧ (∀ f, selected f rs=omegaMat4 (f16Mat f)) ∧
      (∀ r∈rs, r.u∈ks ∧ r.v∈ks) ∧
      (∀ k∈ks, 0<ContractedEndpointBudget.degree rs k) ∧
      c≤ContractedEndpointBudget.C rs ks ∧ FiveFamilyCounts.Family rs.length c ks.length := by
  obtain ⟨freq,nd,degree,family⟩ := FiveFamilyProgram.program_families p hv cost
  obtain ⟨_,_,_,m,n,run,col⟩ := TierDecomp.unpack_valid p hv
  obtain ⟨rs,hp,he⟩ := expansion_exists _ (ExactProducts.spans_outputs p run col)
  obtain ⟨ks,unique,len,cover,used⟩ := SaturatedLeafRows.exact_cover rs Row.u Row.v
  refine ⟨rs,ks,freq.length,unique,he,cover,fun k hk => rows_positive rs k (used k hk),?_,?_⟩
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
  · rw [←hp,SaturatedLeafRows.distinct_map_pairs,List.length_map,←len] at family
    exact family

end Matmul4x4.Proofs.FiveFamilyGraph
