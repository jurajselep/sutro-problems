import Matmul4x4.Proofs.PhysicalMajorCuts
import Matmul4x4.Proofs.MajorLeafCuts
import Matmul4x4.Proofs.LeafEndpointProfile

namespace Matmul4x4.Proofs.TwoMajorEndpointCut
open Pigeonhole Algebra CharacterRows CharacterIntersection TaggedAdjacency
open MajorLeafTables (seen seen_spec pop)
open MajorLeafCatalogue (Major has size all_points)
open MajorLeafCuts (Annihilates two_cut)
open EndpointStarBudget (swap)
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
open PhysicalMajorCuts (cutChars cut_size cut_hits actualMajor actual_zero actual_size actual_eligible)

private abbrev F := Fin 16

private def plane (t : F) : Nat := 65534 &&& (65535 ^^^ seen t)

private theorem plane_bit (t f : F) :
    (plane t).testBit f.val = (decide (0<f.val) && !charBit f t) := by
  have h : ∀ f : F, (65534:Nat).testBit f.val=decide (0<f.val) ∧
      (65535:Nat).testBit f.val=true := by decide
  rw [plane,Nat.testBit_and,Nat.testBit_xor,(h f).1,(h f).2,seen_spec]
  cases charBit f t <;> rfl

private theorem plane_size : ∀ t : F, t≠0 → pop (plane t)=7 := by decide

private theorem plane_hits : ∀ t a : F, t≠0 → pop (plane t &&& seen a)≤4 := by decide

private theorem plane_pair_table :
    (finList 16).all (fun t => t == 0 || (finList 16).all (fun a => (finList 16).all (fun b =>
      decide (pop (plane t &&& (seen a ||| seen b))≤6)))) = true := by decide +kernel

private theorem plane_pair (t a b : F) (ht : t≠0) : pop (plane t &&& (seen a ||| seen b))≤6 := by
  have check := forall_fin_of_all _ plane_pair_table t
  simp only [beq_eq_false_iff_ne.mpr ht,Bool.false_or] at check
  exact of_decide_eq_true (forall_fin_of_all _
    (forall_fin_of_all _ check a) b)

private theorem two_plane (m : Major) (h0 : has m 0=false) (hs : size m=2) :
    ∃ t : F, t≠0 ∧ Annihilates m (plane t) := by
  classical
  by_cases h : ∃ t : F, t≠0 ∧ (MajorLeafCatalogue.tags m).testBit t.val=true
  · obtain ⟨t,ht,hit⟩ := h
    obtain ⟨q,hq,dark,_⟩ := two_cut m h0 hs
    have sub : cutChars q ⊆ cutChars (plane t) := by
      intro f hf
      obtain ⟨pos,rest⟩ := dark f (List.mem_filter.mp hf).2
      exact List.mem_filter.mpr ⟨all_points f,by simp [plane_bit,pos,rest t hit]⟩
    have eq : cutChars q = cutChars (plane t) := by
      have inter : (cutChars (plane t)).filter (fun f => q.testBit f.val) = cutChars q := by
        simp only [cutChars,List.filter_filter]
        apply List.filter_congr
        intro f hf
        cases hb : q.testBit f.val
        · simp
        · have hh := (List.mem_filter.mp (sub (List.mem_filter.mpr ⟨hf,hb⟩))).2
          simp [hh]
      have hsub : (cutChars q).Sublist (cutChars (plane t)) := inter ▸ List.filter_sublist
      exact hsub.eq_of_length (by rw [cut_size,cut_size,hq,plane_size t ht])
    refine ⟨t,ht,fun f hf => dark f ?_⟩
    have hm : f∈cutChars (plane t) := List.mem_filter.mpr ⟨all_points _,hf⟩
    rw [←eq] at hm
    exact (List.mem_filter.mp hm).2
  · refine ⟨1,by decide,?_⟩
    intro f hf
    rw [plane_bit, Bool.and_eq_true] at hf
    refine ⟨of_decide_eq_true hf.1,?_⟩
    intro t hit
    by_cases z : t=0
    · subst t
      exact (show ∀ f : F, charBit f 0=false by decide) f
    · exact False.elim (h ⟨t,z,hit⟩)

private theorem count_pair (t a b : F) (ht : t≠0) :
    sumList (fun f => b2n ([a,b].any (charBit f))) (cutChars (plane t)) ≤ 6 := by
  have eq : sumList (fun f => b2n ([a,b].any (charBit f))) (cutChars (plane t)) =
      pop (plane t &&& (seen a ||| seen b)) := by
    simp only [GlobalEndpointBudget.count_indicator,cutChars,List.filter_filter]
    rw [←cut_size]
    apply congrArg List.length
    apply List.filter_congr
    intro f _
    simp [Nat.testBit_and,Nat.testBit_or,seen_spec,Bool.and_comm]
  exact eq ▸ plane_pair t a b ht

open GlobalEndpointBudget ContractedEndpointBudget
open AllLeafFailures (high misses compatibleTags label operational_leaf incompatible_leaf_count)
open AnnihilatorLeafBudget (incompatible label_of_incident)

variable [DecidableEq LinVec]

/-- A bivalent direction has at most six visits in the annihilating hyperplane.
Each additional visit is charged to a physical degree beyond two, with one
unit retained at every direction of degree at least four. -/
theorem cut_budget (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (used : ∀ k∈ks,0<degree rs k) (majors : (high rs ks).length=2) :
    224 + C rs ks ≤ 6*N rs ks + B rs ks +
      4*sumList (misses rs ks) (AllLeafFailures.near rs ks) := by
  obtain ⟨t,ht,dark⟩ := two_plane (actualMajor rs ks) (actual_zero rs ks)
    ((actual_size rs ks).trans majors)
  let A := cutChars (plane t)
  let bad := incompatible rs ks
  let nonleaf := fun k => decide (2≤degree rs k)
  let large := fun k => decide (4≤degree rs k)
  let visit := fun (f : F) (k : LinVec) => (tags rs k).any (charBit f)
  let litLeaf := fun (f : F) (k : LinVec) => charBit f (label rs k).tag
  have len : A.length=7 := (cut_size _).trans (plane_size t ht)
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
        exact List.mem_filter.mpr ⟨hmem, Bool.and_eq_true.mpr ⟨decide_eq_true big,hvisit⟩⟩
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
          rw [tag,hLit] at off
          contradiction
        exact List.mem_append_right _
          (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨leaf,decide_eq_true outside⟩,tag ▸ hLit⟩)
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
        simpa [nonleaf,large,visit,big,two,e,b2n] using count_pair t a b ht
      · have upper := sumList_le (fun f => b2n (nonleaf k && visit f k)) (fun _ => 1) A (by
          intro f _
          cases nonleaf k && visit f k <;> decide)
        rw [sumList_const,Nat.one_mul,len] at upper
        by_cases quad : 4≤degree rs k <;> simp [large,nonleaf,big,quad,b2n] at * <;> omega
    · simp [nonleaf,large,big,show ¬4≤degree rs k by omega,b2n,sumList_const])
  have scale : ∀ (xs : List LinVec),
      sumList (fun k => 6*b2n (nonleaf k)) xs=6*sumList (fun k => b2n (nonleaf k)) xs := by
    intro xs
    induction xs <;> simp [sumList,Nat.mul_add,*]
  rw [sumList_add,sumList_add,scale,count_indicator,count_indicator] at price
  have visits := sumList_le (fun k => sumList (fun f => b2n (litLeaf f k)) A)
      (fun _ => 4) bad (by
    intro k _
    rw [count_indicator]
    exact (cut_hits (plane t) (label rs k).tag) ▸ plane_hits t _ ht)
  rw [sumList_const] at visits
  have charge : bad.length ≤ sumList (misses rs ks) (AllLeafFailures.near rs ks) :=
    incompatible_leaf_count rs ks he hk
  change _ + C rs ks ≤ 6*N rs ks + B rs ks at price
  omega

/-- The two-major slice of the 40-product, 44-direction family requires two
near characters. This uses the summed near failure budget on the same rows. -/
theorem low_near_impossible (rs : List Row) (ks : List LinVec) (nd : ks.Nodup)
    (he : ∀ f, selected f rs=omegaMat4 (f16Mat f)) (hk : ∀ r∈rs,r.u∈ks ∧ r.v∈ks)
    (used : ∀ k∈ks,0<degree rs k) (p : rs.length=40) (d : ks.length=44)
    (c : 2≤C rs ks) (hh : (high rs ks).length=2)
    (hu : (AllLeafFailures.near rs ks).length≤1) : False := by
  obtain ⟨total,freq,vis,fail,_,_⟩ := leaf_profile rs ks nd he hk used 2 c
  rw [p,d,hh] at total vis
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

#print axioms low_near_impossible
end Matmul4x4.Proofs.TwoMajorEndpointCut
