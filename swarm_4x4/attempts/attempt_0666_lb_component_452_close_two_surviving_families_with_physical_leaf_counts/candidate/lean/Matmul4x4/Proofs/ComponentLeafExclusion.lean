import Matmul4x4.Proofs.LeafEndpointProfile
import Matmul4x4.Proofs.Floor449Census
import Matmul4x4.Proofs.ContractedEndpointBudget

namespace Matmul4x4.Proofs.ComponentLeafExclusion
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


private theorem impossible {p d c B N Z H U failures : Nat}
    (family : (p=39 ∧ d=44 ∧ c=1) ∨ (p=40 ∧ d=43 ∧ c=2))
    (degree : d+N+B=2*p) (many : 2*c≤B)
    (spent : 480+2*H+U+2*B+c+8*Z≤4*d+8*p) (nearCap : failures≤(2+B)*U)
    (leaves : (d-N-Z)*(2-H)≤failures) : False := by
  rcases family with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · have hb : B=2 ∨ B=3 := by omega
    have hh : H=0 ∨ H=1 := by omega
    rcases hb with rfl|rfl <;> rcases hh with rfl|rfl <;> simp_all <;> omega
  · have hb : B=4 ∨ B=5 := by omega
    have hh : H=0 ∨ H=1 := by omega
    rcases hb with rfl|rfl <;> rcases hh with rfl|rfl <;> simp_all <;> omega

theorem forbidden (p : Program) (hv : ValidMatmul4x4 p) (freq : List LinVec) (nd : freq.Nodup)
    (degree : ∀ e∈freq, 4≤((FourUse.collectEssMulWedgesExact (p.inputs.zip (symbolicInputs 4)) p.ops p.outputs).filter
      (fun w : LinVec × LinVec => decide (w.1=e ∨ w.2=e))).length) :
    let ws := FourUse.collectEssMulWedgesExact (p.inputs.zip (symbolicInputs 4)) p.ops p.outputs
    let D := SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd
    ¬ ((ws.length=39 ∧ D=44 ∧ freq.length=1) ∨ (ws.length=40 ∧ D=43 ∧ freq.length=2)) := by
  dsimp only
  intro family
  obtain ⟨_,_,_,_,_,run,col⟩ := unpack_valid p hv
  obtain ⟨rs,hp,he⟩ := expansion_exists _ (ExactProducts.spans_outputs p run col)
  obtain ⟨ks,unique,len,cover,used⟩ := SaturatedLeafRows.exact_cover rs Row.u Row.v
  have many : freq.length ≤ ContractedEndpointBudget.C rs ks := by
    apply nd.length_le_of_subset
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
  rw [←hp,SaturatedLeafRows.distinct_map_pairs,List.length_map,←len] at family
  obtain ⟨total,frequent,spent,nearCap,_,leaves⟩ :=
    ContractedEndpointBudget.leaf_profile rs ks unique he cover (fun k hk => rows_positive rs k (used k hk)) freq.length many
  exact impossible family total frequent spent nearCap leaves

#print axioms forbidden
end Matmul4x4.Proofs.ComponentLeafExclusion
