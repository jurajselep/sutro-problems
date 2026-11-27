import Matmul4x4.Proofs.ExactProducts
import Matmul4x4.Proofs.LoomisWhitney

namespace Matmul4x4.Proofs.TerminalProducts

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.LoomisWhitney Classical

private theorem live_append (pre post : List Inst) {m middle : Mem} {c cm : Nat}
    (hr : runOps m c pre = some (middle, cm)) (outs : List Nat) :
    qLiveExactBefore m (pre ++ post) outs =
      qLiveExactBefore m pre (qLiveExactBefore middle post outs) := by
  induction pre generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    simp [qLiveExactBefore, hr.1]
  | cons i pre ih =>
    simp only [runOps] at hr
    cases hstep : stepInst m c i with
    | none => simp [hstep] at hr
    | some state =>
      obtain ⟨next, cn⟩ := state
      obtain ⟨_, hs⟩ := stepInst_zero_of_some hstep
      simp only [hstep] at hr
      simp only [List.cons_append, qLiveExactBefore, hs, ih hr]

/-- The prefix is counted using the exact addresses demanded by the suffix. -/
theorem products_append (pre post : List Inst) {m middle : Mem} {c cm : Nat}
    (hr : runOps m c pre = some (middle, cm)) (outs : List Nat) :
    collectEssMulWedgesExact m (pre ++ post) outs =
      collectEssMulWedgesExact m pre (qLiveExactBefore middle post outs) ++
        collectEssMulWedgesExact middle post outs := by
  induction pre generalizing m c with
  | nil =>
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at hr
    simp [collectEssMulWedgesExact, hr.1]
  | cons i pre ih =>
    simp only [runOps] at hr
    cases hstep : stepInst m c i with
    | none => simp [hstep] at hr
    | some state =>
      obtain ⟨next, cn⟩ := state
      obtain ⟨_, hs⟩ := stepInst_zero_of_some hstep
      simp only [hstep] at hr
      cases i with
      | add | sub | copy =>
        simpa only [List.cons_append, collectEssMulWedgesExact, hs] using ih hr
      | mul d s t =>
        simp only [List.cons_append, collectEssMulWedgesExact, hs]
        rw [live_append pre post hr, ih hr]
        split <;> simp_all
        split <;> rfl

private def productVectors (products : List (LinVec × LinVec)) : List LinVec :=
  products.flatMap fun (u, v) => [u, v]

private theorem productVectors_length (products : List (LinVec × LinVec)) :
    (productVectors products).length = 2 * products.length := by
  induction products with
  | nil => rfl
  | cons uv rest ih =>
    simp [productVectors, List.length_flatMap] at ih ⊢
    omega

private theorem wedge_image (products : List (LinVec × LinVec)) {q : QuadForm}
    (hq : InSpan quadXorMod (products.map fun uv => wedge uv.1 uv.2) q) :
    ImInSpan (productVectors products) q := by
  have hgen : ∀ uv ∈ products, ImInSpan (productVectors products) (wedge uv.1 uv.2) := by
    rintro ⟨u,v⟩ huv j
    rw [iota_wedge]
    have hu : u ∈ productVectors products := List.mem_flatMap.mpr ⟨(u,v), huv, by simp⟩
    have hv : v ∈ productVectors products := List.mem_flatMap.mpr ⟨(u,v), huv, by simp⟩
    exact inSpan_add linXorMod _ (inSpan_vScale _ _ (inSpan_mem linXorMod _ hv))
      (inSpan_vScale _ _ (inSpan_mem linXorMod _ hu))
  let gs := productVectors products
  suffices ∀ (ws : List (LinVec × LinVec)) (mask : Nat),
      (∀ uv ∈ ws, ImInSpan gs (wedge uv.1 uv.2)) →
      ImInSpan gs (comb quadXorMod (ws.map fun uv => wedge uv.1 uv.2) mask) by
    obtain ⟨mask, _, rfl⟩ := hq
    exact this products mask hgen
  intro ws mask hw
  induction ws generalizing mask with
  | nil => intro _; exact inSpan_zero linXorMod gs
  | cons uv rest ih =>
    simp only [List.map_cons, comb]
    have ht := ih (mask / 2) (fun x hx => hw x (List.Mem.tail _ hx))
    split
    · exact imInSpan_qAdd (hw uv (List.Mem.head _)) ht
    · exact ht

/-- A single image span covers all exact-live quadratic values at the cut,
    including any carry that is live across it. The unused suffix products
    are subtracted from the available product budget. -/
theorem live_cut_image (p : Program) (pre post : List Inst) (hops : p.ops = pre ++ post)
    {middle : Mem} {cm : Nat}
    (hr : runOps (List.zip p.inputs (symbolicInputs 4)) 0 pre = some (middle, cm)) :
    ∃ gs : List LinVec,
      gs.length + 2 * (collectEssMulWedgesExact middle post p.outputs).length =
        2 * (collectEssMulWedgesExact (List.zip p.inputs (symbolicInputs 4)) p.ops p.outputs).length ∧
      ∀ a ∈ qLiveExactBefore middle post p.outputs, ∀ v, memGet middle a = some v →
        ImInSpan gs (qOfPoly v) := by
  let m := List.zip p.inputs (symbolicInputs 4)
  let live := qLiveExactBefore middle post p.outputs
  let products := collectEssMulWedgesExact m pre live
  refine ⟨productVectors products, ?_, ?_⟩
  · rw [hops, products_append pre post hr, List.length_append, productVectors_length]
    change 2 * products.length + 2 * _ = 2 * (products.length + _)
    omega
  · intro a ha v hv
    apply wedge_image
    exact essMulWedgesExact_span_outputs pre m middle 0 cm live [] hr
      (fun b w hw => (initMem_validDeg_and_qZero p.inputs b w hw).1)
      (fun b _ w hw => by
        rw [(initMem_validDeg_and_qZero p.inputs b w hw).2]
        exact inSpan_zero quadXorMod []) a ha v hv

private theorem live_source_or_stays {m next : Mem} {i : Inst} {out : List Nat} {a : Nat}
    (ha : a ∈ stepQLiveExact m next i out) :
    a ∈ instSrcs i ∨ (a ∈ out ∧ a ≠ instDst i) := by
  have stays {d : Nat} (h : a ∈ out.filter (fun x => decide (x ≠ d))) :
      a ∈ out ∧ a ≠ d :=
    let ⟨hout, hne⟩ := List.mem_filter.mp h
    ⟨hout, of_decide_eq_true hne⟩
  cases i <;> simp only [stepQLiveExact, instDst] at ha ⊢
  case mul => exact Or.inr (stays ha)
  all_goals
    split at ha
    · split at ha
      · split at ha
        · exact Or.inr (stays ha)
        · rcases List.mem_append.mp ha with h | h
          · exact Or.inl (List.mem_filter.mp h).1
          · exact Or.inr (stays h)
      · exact Or.inr (stays ha)
    · rename_i hn
      exact Or.inr ⟨ha, fun he => hn (decide_eq_true (he ▸ ha))⟩

private noncomputable def paid (S : Nat) (m : Mem) (a : Nat) : Bool :=
  match memGet m a with
  | some v => decide (a > S ∧ isQNonZero v)
  | none => false

private theorem paid_length (S : Nat) (m : Mem) (srcs : List Nat) :
    (srcs.filter (paid S m)).length = readPredCount isQNonZero S m srcs := by
  induction srcs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.filter_cons, readPredCount, sumList_cons] at ih ⊢
    cases hm : memGet m a with
    | none => simpa [paid, hm] using ih
    | some v =>
      simp only [paid, hm]
      cases decide (a > S ∧ isQNonZero v) <;> simp [b2n, ih, Nat.add_comm]

private theorem live_carries_le_reads_aux (ops : List Inst) (S : Nat) (m : Mem) (outs carries : List Nat)
    (hn : carries.Nodup)
    (hl : ∀ a ∈ carries,
      a ∈ qLiveExactBefore m ops outs ∧
        (a ∉ outs ∨ a ∈ ops.map instDst) ∧ paid S m a = true) :
    carries.length ≤ traceCount isQNonZero S m ops := by
  induction ops generalizing m carries with
  | nil =>
    cases carries with
    | nil => simp [traceCount]
    | cons a rest =>
      obtain ⟨ha, ho, _⟩ := hl a (List.Mem.head _)
      exact False.elim (ho.elim (fun hnout => hnout ha) (by simp))
  | cons i rest ih =>
    cases hs : stepInst m 0 i with
    | none =>
      cases carries with
      | nil => exact Nat.zero_le _
      | cons a rest =>
        have ha := (hl a (List.Mem.head _)).1
        simp [qLiveExactBefore, hs] at ha
    | some state =>
      obtain ⟨next, cn⟩ := state
      let hit := carries.filter fun a => decide (a ∈ instSrcs i)
      let keep := carries.filter fun a => decide (a ∉ instSrcs i)
      have hpart : hit.length + keep.length = carries.length :=
        (filter_partition_length (fun a => decide (a ∈ instSrcs i))
          (fun a => decide (a ∉ instSrcs i)) carries (by intro a _; simp)).symm
      have hhit : hit.length ≤ readPredCount isQNonZero S m (instSrcs i) := by
        rw [← paid_length]
        apply List.Nodup.length_le_of_subset (hn.filter _)
        intro a ha
        obtain ⟨hc, hs⟩ := List.mem_filter.mp ha
        exact List.mem_filter.mpr ⟨of_decide_eq_true hs, (hl a hc).2.2⟩
      have hkeep : keep.length ≤ traceCount isQNonZero S next rest := by
        apply ih next keep (hn.filter _)
        intro a ha
        obtain ⟨hc, hnread⟩ := List.mem_filter.mp ha
        obtain ⟨hlive, hout, hpaid⟩ := hl a hc
        rw [qLiveExactBefore, hs] at hlive
        rcases live_source_or_stays hlive with hsrc | ⟨hnext, hne⟩
        · exact False.elim (of_decide_eq_true hnread hsrc)
        · have hout' : a ∉ outs ∨ a ∈ rest.map instDst := by
            rcases hout with hnout | hwrite
            · exact Or.inl hnout
            · exact Or.inr ((List.mem_cons.mp hwrite).resolve_left hne)
          refine ⟨hnext, hout', ?_⟩
          simpa only [paid, stepInst_other_eq hs hne] using hpaid
      simp only [traceCount, hs]
      omega

/-- Distinct expensive exact-live quadratic values at a cut require distinct
    paid suffix reads when their current versions cannot exit directly. -/
theorem live_carries_le_reads (ops : List Inst) (S : Nat) (m : Mem) (outs carries : List Nat)
    (hn : carries.Nodup)
    (hl : ∀ a ∈ carries,
      a ∈ qLiveExactBefore m ops outs ∧
        (a ∉ outs ∨ a ∈ ops.map instDst) ∧ S < a ∧
        ∃ v, memGet m a = some v ∧ isQNonZero v) :
    carries.length ≤ traceCount isQNonZero S m ops := by
  apply live_carries_le_reads_aux ops S m outs carries hn
  intro a ha
  obtain ⟨hlive, hout, hgt, v, hv, hq⟩ := hl a ha
  exact ⟨hlive, hout, by simp [paid, hv, hgt, hq]⟩

end Matmul4x4.Proofs.TerminalProducts
