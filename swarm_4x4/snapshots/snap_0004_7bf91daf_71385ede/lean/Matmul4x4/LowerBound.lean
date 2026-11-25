import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.Basic
import Matmul4x4.Proofs.Algebra
import Matmul4x4.Proofs.QuadAddBound
import Matmul4x4.Proofs.MulBound

namespace Matmul4x4.LowerBound

open Matmul4x4.Spec
open Matmul4x4.Proofs.Basic
open Matmul4x4.Proofs.Algebra
open Matmul4x4.Proofs.QuadAddBound
open Matmul4x4.Proofs.MulBound

/-- Current best Lean-verified unconditional lower bound on 4x4 matmul cost:
    `50` (16 distinct exit reads)
  + `75` (`≥ 25` productive quadratic additions/subtractions at `≥ 3` each)
  + `86` (joint $\mathbb{F}_{16}^\times \times \mathbb{F}_{16}^\times$ rank-compression + Tier-0/1 input first-reads)
  + `74` (`28 + 23 + 16 + 7` higher-tier essential input reads outside scratchpads `4, 9, 16, 25`)
  = `285`. -/
def bestLBScore : Nat := 285

private theorem zip_props (xs ys : List Nat) (hlen : xs.length = ys.length) :
    (List.zip xs ys).length = ys.length ∧
    (List.zip xs ys).map Prod.snd = ys ∧
    (∀ ua, InList ua (List.zip xs ys) →
      ∃ k, k < xs.length ∧ ua = (nthDef 0 xs k, nthDef 0 ys k)) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl, rfl, (fun _ h => by cases h)⟩
    | cons _ _ => cases hlen
  | cons x rx ih =>
    cases ys with
    | nil => cases hlen
    | cons y ry =>
      simp only [List.length_cons] at hlen
      have hrlen : rx.length = ry.length := by omega
      obtain ⟨hzl, hzm, hzk⟩ := ih ry hrlen
      refine ⟨?_, ?_, ?_⟩
      · change (List.zip rx ry).length + 1 = ry.length + 1
        rw [hzl]
      · change y :: (List.zip rx ry).map Prod.snd = y :: ry
        rw [hzm]
      · intro ua hua
        cases hua with
        | inl heq =>
          exact ⟨0, (by simp only [List.length_cons]; omega), heq⟩
        | inr hm =>
          obtain ⟨k, hk, huak⟩ := hzk ua hm
          exact ⟨k + 1, (by simp only [List.length_cons]; omega), huak⟩

theorem matmul_4x4_lower_bound : ∀ p : Program, ValidMatmul4x4 p → p.cost ≥ bestLBScore := by
  intro p hvalid
  dsimp only [ValidMatmul4x4, scoreMatmul] at hvalid
  cases hsim : simulate p (symbolicInputs 4) with
  | none => rw [hsim] at hvalid; cases hvalid
  | some pair =>
    obtain ⟨actual, simCost⟩ := pair
    rw [hsim] at hvalid
    dsimp only [] at hvalid
    cases hact_beq : (actual == expectedMatmulOutputs 4) with
    | false => rw [ite_false_bool hact_beq] at hvalid; cases hvalid
    | true =>
      rw [expectedMatmulOutputs_4_eq] at hact_beq
      have hact_eq : actual = expectedList4 :=
        listPoly_eq_of_beq_coeffOne expectedList4_allCoeffOne hact_beq
      rw [hact_eq] at hsim
      dsimp only [simulate] at hsim
      cases hlen_ne : (p.inputs.length != (symbolicInputs 4).length) with
      | true => rw [ite_true_bool hlen_ne] at hsim; cases hsim
      | false =>
        rw [ite_false_bool hlen_ne] at hsim
        have hsym_len : (symbolicInputs 4).length = 32 := rfl
        rw [hsym_len] at hlen_ne
        have hin_len : p.inputs.length = 32 :=
          nat_eq_of_beq (bool_not_eq_false hlen_ne)
        cases hall_neg : (!(p.inputs.all (· ≥ 1))) with
        | true => rw [ite_true_bool hall_neg] at hsim; cases hsim
        | false =>
          rw [ite_false_bool hall_neg] at hsim
          have hin_pos : ∀ a, InList a p.inputs → 1 ≤ a :=
            list_all_ge_one (bool_not_eq_false hall_neg)
          cases hdist_neg : (!(allDistinct p.inputs)) with
          | true => rw [ite_true_bool hdist_neg] at hsim; cases hsim
          | false =>
            rw [ite_false_bool hdist_neg] at hsim
            have hin_nd : NoDupN p.inputs :=
              allDistinct_to_NoDupN (bool_not_eq_false hdist_neg)
            cases hrun : runOps (List.zip p.inputs (symbolicInputs 4)) 0 p.ops with
            | none => rw [hrun] at hsim; cases hsim
            | some rpair =>
              obtain ⟨finalMem, opsCost⟩ := rpair
              rw [hrun] at hsim
              dsimp only [] at hsim
              -- 1. Exit cost ≥ 50 and all 16 expected outputs reside in `finalMem`
              obtain ⟨hexit50, hout_mem⟩ := exitCost_ge_50 hsim
              -- 2. Single-pass trace decomposition of `p.ops`
              rw [symbolicInputs_4_eq] at hrun
              have hinit_val : ∀ a q, memGet (List.zip p.inputs (symVars32.map (fun u => [([u], (1 : Int))]))) a = some q →
                  ValidPoly q :=
                fun a q h => (initMem_valid_and_pool p.inputs symVars32 a q h).1
              have hinit_pool : ∀ a q, memGet (List.zip p.inputs (symVars32.map (fun u => [([u], (1 : Int))]))) a = some q →
                  InPool [] [] q :=
                fun a q h => (initMem_valid_and_pool p.inputs symVars32 a q h).2.1
              obtain ⟨quadAdded, quadStackF, otherSteps, hqlen, hops_split, hval_st, hgs, hfmem, hinv_all⟩ :=
                runOps_decompose p.ops _ 0 finalMem opsCost [] [] hinit_val hinit_pool trivial hrun
              have hqlen_eq : quadStackF.length = quadAdded := by
                simp only [List.length_nil] at hqlen
                omega
              -- 3. Quadratic addition DAG bound: `25 ≤ quadAdded` (`75 ≤ 3 * quadAdded`)
              have hmul_r2 := stepProds_isRank2 hval_st
              have hout_pool : ∀ idx, idx < 16 →
                  InPool (mulProdsAll [] otherSteps) quadStackF (nthDef [] expectedList4 idx) := by
                intro idx hlt
                have hexp_len : expectedList4.length = 16 := rfl
                have hin_exp := nthDef_inList [] expectedList4 idx (by rw [hexp_len]; exact hlt)
                obtain ⟨a, hget⟩ := hout_mem _ hin_exp
                exact (hfmem a _ hget).2
              have hquad25 : 25 ≤ quadAdded := by
                rw [← hqlen_eq]
                exact quadStack_ge_25 hmul_r2 hgs hout_pool
              -- 4. Multiplicative $\mathbb{F}_{16}^\times \times \mathbb{F}_{16}^\times$ bound: `7200 ≤ sumStepsWeight otherSteps`
              have hspan_cPoly : ∀ i j, i < 4 → j < 4 →
                  InQuadSpan (stepProds otherSteps) (cPoly i j) := by
                intro i j hi hj
                have hidx_lt : 4 * i + j < 16 := by omega
                have hpool_ij := hout_pool (4 * i + j) hidx_lt
                rw [nthDef_expectedList4 (4 * i + j) hidx_lt] at hpool_ij
                have hdiv : (4 * i + j) / 4 = i := by omega
                have hmod : (4 * i + j) % 4 = j := by omega
                rw [hdiv, hmod] at hpool_ij
                have hsp1 := inPool_to_quadSpan_muls hgs (cPoly i j) hpool_ij
                exact inQuadSpan_mono (fun m hm => by
                  have hsub := mulProdsAll_subset [] otherSteps m hm
                  rw [list_append_nil_poly] at hsub
                  exact hsub) hsp1
              have hw7200 : 7200 ≤ sumStepsWeight otherSteps :=
                sumStepsWeight_ge_7200 hval_st hspan_cPoly
              -- 5. Active input first-read matching & joint Tier 0..5 bound on `otherSteps`
              let active0 := List.zip symVars32 p.inputs
              have hsym_eq_in : symVars32.length = p.inputs.length := by
                rw [symVars32_length, hin_len]
              obtain ⟨hact_len, hact_snd, hact_mem⟩ := zip_props symVars32 p.inputs hsym_eq_in
              have hact_nd : NoDupN (active0.map Prod.snd) := by
                dsimp only [active0]; rw [hact_snd]; exact hin_nd
              have hnd_sym : NoDupN symVars32 := allDistinct_to_NoDupN symVars32_distinct
              have hact_match : ∀ ua, InList ua active0 →
                  ∃ st, InList st otherSteps ∧ stepMatchesInput ua.1 ua.2 st = true := by
                intro ua hua
                obtain ⟨k, hk_sym, hua_eq⟩ := hact_mem ua hua
                have hk32 : k < 32 := by rw [symVars32_length] at hk_sym; exact hk_sym
                have hk_in : k < p.inputs.length := by rw [hin_len]; exact hk32
                have hinit_k := initMem_var_unique p.inputs symVars32 hsym_eq_in.symm hnd_sym k hk_in
                rw [nthDef_symVars32 k hk32] at hinit_k hua_eq
                rw [hua_eq]
                cases hinv_all k (nthDef 0 p.inputs k) hinit_k with
                | inl hex => exact hex
                | inr hall_f =>
                  obtain ⟨hw_exp, hw_var, hw_ne⟩ := witnessOut_props k hk32
                  obtain ⟨aw, hget_w⟩ := hout_mem _ hw_exp
                  obtain ⟨_, hw_eq⟩ := hall_f aw _ hget_w hw_var
                  exact False.elim (hw_ne hw_eq)
              obtain ⟨hreads_act, hjoint148⟩ :=
                active_accounting_ind otherSteps active0 hval_st hact_nd hact_match
              dsimp only [active0] at hjoint148
              rw [hact_len, hact_snd, hin_len] at hjoint148
              have hc1_in : 31 ≤ countGt 1 p.inputs := by
                have hc := countGt_ge_sub hin_nd hin_pos 1
                omega
              let oReads := allOtherReads otherSteps
              have hr01_ge_86 : 86 ≤ countGt 0 oReads + countGt 1 oReads := by
                dsimp only [oReads]
                omega
              -- All 32 distinct input addresses appear in `oReads`
              have hin_sub_oReads : ∀ a, InList a p.inputs → InList a oReads := by
                intro a ha
                have ha_snd : InList a (active0.map Prod.snd) := by
                  dsimp only [active0]; rw [hact_snd]; exact ha
                obtain ⟨ua, hua, ha_eq⟩ := (inList_map_iff Prod.snd active0 a).mp ha_snd
                rw [← ha_eq]
                exact hreads_act ua hua
              have hc4 : 28 ≤ countGt 4 oReads := by
                have h1 := countGt_ge_sub hin_nd hin_pos 4
                have h2 := countGt_le_of_subset_nodup 4 hin_nd hin_sub_oReads
                omega
              have hc9 : 23 ≤ countGt 9 oReads := by
                have h1 := countGt_ge_sub hin_nd hin_pos 9
                have h2 := countGt_le_of_subset_nodup 9 hin_nd hin_sub_oReads
                omega
              have hc16 : 16 ≤ countGt 16 oReads := by
                have h1 := countGt_ge_sub hin_nd hin_pos 16
                have h2 := countGt_le_of_subset_nodup 16 hin_nd hin_sub_oReads
                omega
              have hc25 : 7 ≤ countGt 25 oReads := by
                have h1 := countGt_ge_sub hin_nd hin_pos 25
                have h2 := countGt_le_of_subset_nodup 25 hin_nd hin_sub_oReads
                omega
              have hoReads_cost := foldl_addrCost_ge_tiers oReads 0
              unfold Program.cost bestLBScore
              dsimp only [oReads] at hoReads_cost hr01_ge_86 hc4 hc9 hc16 hc25
              omega

end Matmul4x4.LowerBound
