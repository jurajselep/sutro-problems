import Matmul4x4.Proofs.LoomisWhitney

namespace Matmul4x4.Proofs.SuffixQuotient

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Matmul4x4.Proofs.LoomisWhitney Classical

private def operandList (products : List (LinVec × LinVec)) : List LinVec :=
  products.flatMap fun (u, v) => [u, v]

private theorem operandList_length (products : List (LinVec × LinVec)) :
    (operandList products).length = 2 * products.length := by
  induction products with
  | nil => rfl
  | cons uv rest ih =>
    simp [operandList, List.length_flatMap] at ih ⊢
    omega

private theorem wedge_image (products : List (LinVec × LinVec)) {u v : LinVec}
    (h : (u, v) ∈ products) : ImInSpan (operandList products) (wedge u v) := by
  intro j
  rw [iota_wedge]
  have hu : u ∈ operandList products := List.mem_flatMap.mpr ⟨(u,v), h, by simp⟩
  have hv : v ∈ operandList products := List.mem_flatMap.mpr ⟨(u,v), h, by simp⟩
  exact inSpan_add linXorMod _ (inSpan_vScale _ _ (inSpan_mem linXorMod _ hv))
    (inSpan_vScale _ _ (inSpan_mem linXorMod _ hu))

private theorem span_mixed (carries : List QuadForm) (products : List (LinVec × LinVec))
    {q : QuadForm}
    (h : InSpan quadXorMod (carries ++ products.map (fun w => wedge w.1 w.2)) q) :
    ∃ r, InSpan quadXorMod carries r ∧ ImInSpan (operandList products) (qAdd q r) := by
  have go : ∀ (generators : List QuadForm),
      (∀ g ∈ generators,
        ∃ r, InSpan quadXorMod carries r ∧ ImInSpan (operandList products) (qAdd g r)) →
      ∀ mask, ∃ r, InSpan quadXorMod carries r ∧
        ImInSpan (operandList products) (qAdd (comb quadXorMod generators mask) r) := by
    intro generators
    induction generators with
    | nil =>
      intro _ _
      refine ⟨qZero, inSpan_zero quadXorMod _, ?_⟩
      change ImInSpan _ (quadXorMod.add quadXorMod.zero quadXorMod.zero)
      rw [quadXorMod.add_zero]
      intro j
      exact inSpan_zero linXorMod _
    | cons g tail ih =>
      intro hall mask
      obtain ⟨r, hr, hir⟩ := ih (fun x hx => hall x (List.Mem.tail _ hx)) (mask / 2)
      simp only [comb]
      split
      · obtain ⟨s, hs, his⟩ := hall g (List.Mem.head _)
        refine ⟨qAdd s r, inSpan_add quadXorMod _ hs hr, ?_⟩
        have he : qAdd (qAdd g (comb quadXorMod tail (mask / 2))) (qAdd s r) =
            qAdd (qAdd g s) (qAdd (comb quadXorMod tail (mask / 2)) r) := by
          funext i j
          simp only [qAdd]
          cases g i j <;> cases s i j <;> cases r i j <;>
            cases comb quadXorMod tail (mask / 2) i j <;> rfl
        rw [show quadXorMod.add = qAdd from rfl, he]
        exact imInSpan_qAdd his hir
      · exact ⟨r, hr, hir⟩
  obtain ⟨mask, _, rfl⟩ := h
  apply go
  intro g hg
  rcases List.mem_append.mp hg with hc | hp
  · refine ⟨g, inSpan_mem quadXorMod _ hc, ?_⟩
    change ImInSpan _ (quadXorMod.add g g)
    rw [quadXorMod.add_self]
    intro j
    exact inSpan_zero linXorMod _
  · obtain ⟨⟨u,v⟩, huv, rfl⟩ := List.mem_map.mp hp
    refine ⟨qZero, inSpan_zero quadXorMod _, ?_⟩
    change ImInSpan _ (quadXorMod.add (wedge u v) quadXorMod.zero)
    rw [quadXorMod.add_zero]
    exact wedge_image products huv

/-- Any set of requested outputs supported by the suffix needs enough cut values
    to account for its dimension modulo the span of suffix operands. -/
theorem suffix_cut_bound (p : Program) (post : List Inst)
    {m f : Mem} {c cf : Nat}
    (hr : runOps m c post = some (f, cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (outs : List (Fin 16)) (hn : NoDup outs) (carries : List QuadForm)
    (hl : ∀ a ∈ qLiveExactBefore m post p.outputs, ∀ v, memGet m a = some v →
      InSpan quadXorMod carries (qOfPoly v)) :
    minDimLW (outs.length - carries.length) ≤
      2 * (collectEssMulWedgesExact m post p.outputs).length := by
  let products := collectEssMulWedgesExact m post p.outputs
  rw [← operandList_length products]
  apply loomis_whitney_minDim outs carries _ hn
  intro idx _
  obtain ⟨hlen, _, hout⟩ := collectOutputs_props p.outputs hc
  rw [expectedMatmulOutputs4_len] at hlen
  have hi : idx.val < p.outputs.length := by rw [hlen]; exact idx.isLt
  have hq : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
    have he : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
    conv => lhs; rw [he]
    exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
  apply span_mixed
  rw [← hq]
  exact essMulWedgesExact_span_from_quads post m f c cf p.outputs carries hr hd hl
    _ (nthDef_mem 0 p.outputs _ hi) _ (hout _ hi)

-- Suffix read injection adapted from attempt 77.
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

private theorem exists_nodup_cover (xs : List Nat) :
    ∃ ys : List Nat, ys.Nodup ∧ ∀ a, a ∈ ys ↔ a ∈ xs := by
  induction xs with
  | nil => exact ⟨[], by simp⟩
  | cons a xs ih =>
    obtain ⟨ys, hn, hm⟩ := ih
    by_cases ha : a ∈ ys
    · refine ⟨ys, hn, fun b => ?_⟩
      rw [List.mem_cons]
      exact ⟨fun hb => Or.inr ((hm b).1 hb), fun hb => hb.elim (· ▸ ha) (hm b).2⟩
    · exact ⟨a :: ys, List.nodup_cons.mpr ⟨ha, hn⟩, fun b => by simp [hm]⟩

private theorem paid_generator_cover (p : Program) (post : List Inst) (threshold : Nat)
    (m : Mem)
    (free : List QuadForm)
    (hfree : ∀ a ∈ qLiveExactBefore m post p.outputs, ∀ v, memGet m a = some v →
      (a ≤ threshold ∨ (a ∈ p.outputs ∧ a ∉ post.map instDst)) →
      InSpan quadXorMod free (qOfPoly v))
    : ∃ forms : List QuadForm, forms.length ≤ traceCount isQNonZero threshold m post ∧
      ∀ a ∈ qLiveExactBefore m post p.outputs, ∀ v, memGet m a = some v →
        InSpan quadXorMod (free ++ forms) (qOfPoly v) := by
  obtain ⟨live, hn, hm⟩ := exists_nodup_cover (qLiveExactBefore m post p.outputs)
  let paidAddrs := live.filter fun a =>
    paid threshold m a && decide (a ∉ p.outputs ∨ a ∈ post.map instDst)
  have hpaid : ∀ a ∈ paidAddrs,
      a ∈ qLiveExactBefore m post p.outputs ∧
        (a ∉ p.outputs ∨ a ∈ post.map instDst) ∧ paid threshold m a = true := by
    intro a ha
    obtain ⟨hmem, htest⟩ := List.mem_filter.mp ha
    obtain ⟨hq, ho⟩ := Bool.and_eq_true_iff.mp htest
    exact ⟨(hm a).1 hmem, of_decide_eq_true ho, hq⟩
  let carryValue (a : Nat) := qOfPoly ((memGet m a).getD [])
  have hcount := live_carries_le_reads_aux post threshold m p.outputs paidAddrs
    (hn.filter _) hpaid
  refine ⟨paidAddrs.map carryValue, by simpa using hcount, ?_⟩
  intro a ha v hv
  by_cases hq : qOfPoly v = qZero
  · rw [hq]
    exact inSpan_zero quadXorMod _
  by_cases hf : a ≤ threshold ∨ (a ∈ p.outputs ∧ a ∉ post.map instDst)
  · exact inSpan_mono quadXorMod _
      (fun q hq => inSpan_mem quadXorMod _ (List.mem_append_left _ hq)) (hfree a ha v hv hf)
  · have ht : threshold < a := by
      apply Classical.byContradiction
      intro hn
      exact hf (Or.inl (by omega))
    have ho : a ∉ p.outputs ∨ a ∈ post.map instDst := by
      by_cases hx : a ∈ p.outputs
      · exact Or.inr (Classical.byContradiction fun hnx => hf (Or.inr ⟨hx, hnx⟩))
      · exact Or.inl hx
    have hp : a ∈ paidAddrs := List.mem_filter.mpr
      ⟨(hm a).2 ha, by simp only [paid, hv, decide_eq_true (And.intro ht (show isQNonZero v from hq)), decide_eq_true ho, Bool.and_self]⟩
    exact inSpan_mem quadXorMod _ (List.mem_append_right _
      (List.mem_map.mpr ⟨a, hp, by simp [carryValue, hv]⟩))

/-- A cut with few free generators and too few suffix products forces a
    quadratic instruction read above the threshold. Final output versions
    may be included in the free generators because exit reads are separate. -/
theorem expensive_read_of_cut (p : Program) (post : List Inst) (threshold : Nat)
    {m f : Mem} {c cf : Nat}
    (hr : runOps m c post = some (f, cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (free : List QuadForm)
    (hfree : ∀ a ∈ qLiveExactBefore m post p.outputs, ∀ v, memGet m a = some v →
      (a ≤ threshold ∨ (a ∈ p.outputs ∧ a ∉ post.map instDst)) →
      InSpan quadXorMod free (qOfPoly v))
    (budget : Nat)
    (hsmall : 2 * (collectEssMulWedgesExact m post p.outputs).length <
      minDimLW (16 - (free.length + budget))) :
    budget < traceCount isQNonZero threshold m post := by
  obtain ⟨forms, hcount, hcover⟩ := paid_generator_cover p post threshold m free hfree
  have hbound := suffix_cut_bound p post hr hc hd (finList 16) (noDup_finList 16)
    (free ++ forms) hcover
  simp only [length_finList, List.length_append] at hbound
  have hmDim : ∀ a b : Nat, a ≤ b → minDimLW a ≤ minDimLW b := by
    intro a b hab
    unfold minDimLW
    simp only [beq_iff_eq]
    repeat first | omega | split
  apply Classical.byContradiction
  intro h
  have hsub : 16 - (free.length + budget) ≤ 16 - (free.length + forms.length) := by omega
  have hf := hmDim _ _ hsub
  omega

/-- Three remaining products cannot generate any nonzero target combination. -/
theorem late_cut_reads (p : Program) (post : List Inst) (threshold : Nat)
    {m f : Mem} {c cf : Nat}
    (hr : runOps m c post = some (f, cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (free : List QuadForm)
    (hfree : ∀ a ∈ qLiveExactBefore m post p.outputs, ∀ v, memGet m a = some v →
      (a ≤ threshold ∨ (a ∈ p.outputs ∧ a ∉ post.map instDst)) →
      InSpan quadXorMod free (qOfPoly v))
    (hthree : (collectEssMulWedgesExact m post p.outputs).length ≤ 3) :
    16 ≤ free.length + traceCount isQNonZero threshold m post := by
  let budget := traceCount isQNonZero threshold m post
  apply Classical.byContradiction
  intro hn
  have hreq : 0 < 16 - (free.length + budget) := by omega
  have hsmall : 2 * (collectEssMulWedgesExact m post p.outputs).length <
      minDimLW (16 - (free.length + budget)) := by
    unfold minDimLW
    simp only [beq_iff_eq]
    repeat first | omega | split
  exact Nat.lt_irrefl _ (expensive_read_of_cut p post threshold hr hc hd free hfree budget hsmall)

/-- If a nonzero product with both source cells cheap starts the final three
    essential products, at least fourteen outputs' worth of cut information
    must come from finalized expensive outputs or expensive quadratic reads. -/
theorem late_cheap_sources (p : Program) (tail : List Inst) (d u v : Nat)
    {m m' f : Mem} {c c' cf : Nat} {prod : Poly}
    (hstep : stepInst m c (.mul d u v) = some (m', c'))
    (hp : memGet m' d = some prod) (hnz : qOfPoly prod ≠ qZero)
    (hr : runOps m c (.mul d u v :: tail) = some (f, cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (hd : ∀ a w, memGet m a = some w → ValidDeg w)
    (hzero : memGet m 0 = none)
    (hu : 1 ≤ u ∧ u ≤ 4) (hv : 1 ≤ v ∧ v ≤ 4)
    (hthree : (collectEssMulWedgesExact m (.mul d u v :: tail) p.outputs).length ≤ 3) :
    let post := .mul d u v :: tail
    let finals := p.outputs.filter (fun a => decide (4 < a ∧ a ∉ post.map instDst))
    14 ≤ finals.length + traceCount isQNonZero 4 m post := by
  obtain ⟨left, right, result, hleft, hright, hmul, hm'⟩ := stepInst_mul_inv hstep
  have hres : result = prod := by
    rw [hm', memGet_memSet_eq] at hp
    exact Option.some.inj hp
  subst result
  obtain ⟨_, _, hwedge, hquad⟩ := polyMulChecked_props (hd _ _ hleft) (hd _ _ hright) hmul
  obtain ⟨hql, hqr⟩ := hquad hnz
  have hne : u ≠ v := by
    intro he
    subst v
    rw [hleft] at hright
    cases Option.some.inj hright
    apply hnz
    rw [hwedge]
    funext a b
    change bxor (lOfPoly left a && lOfPoly left b) (lOfPoly left b && lOfPoly left a) = false
    rw [Bool.and_comm (lOfPoly left a) (lOfPoly left b), bxor_self]
  let post := .mul d u v :: tail
  let finals := p.outputs.filter (fun a => decide (4 < a ∧ a ∉ post.map instDst))
  let cheap := [1,2,3,4].filter (fun a => decide (a ≠ u ∧ a ≠ v))
  have hlen : cheap.length = 2 := by
    have hu' : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 := by omega
    have hv' : v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega
    rcases hu' with rfl | rfl | rfl | rfl <;>
      rcases hv' with rfl | rfl | rfl | rfl <;> first | contradiction | rfl
  let free := (cheap ++ finals).map (fun a => qOfPoly ((memGet m a).getD []))
  have hread := late_cut_reads p post 4 hr hc hd free (by
    intro a _ w hw hf
    by_cases hau : a = u
    · subst a
      rw [hleft] at hw
      cases Option.some.inj hw
      rw [hql]
      exact inSpan_zero quadXorMod _
    by_cases hav : a = v
    · subst a
      rw [hright] at hw
      cases Option.some.inj hw
      rw [hqr]
      exact inSpan_zero quadXorMod _
    have hpos : 1 ≤ a := by
      cases a with
      | zero => rw [hzero] at hw; contradiction
      | succ _ => omega
    apply inSpan_mem quadXorMod
    apply List.mem_map.mpr
    refine ⟨a, ?_, by simp [hw]⟩
    by_cases ht : a ≤ 4
    · apply List.mem_append_left
      have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
      have hm : a ∈ [1,2,3,4] := by
        rcases hcases with rfl | rfl | rfl | rfl <;> decide
      exact List.mem_filter.mpr ⟨hm, decide_eq_true ⟨hau, hav⟩⟩
    · obtain ⟨hmem, hwrite⟩ := hf.resolve_left ht
      exact List.mem_append_right _ (List.mem_filter.mpr
        ⟨hmem, decide_eq_true ⟨by omega, hwrite⟩⟩)) hthree
  simp only [free, List.length_map, List.length_append, hlen] at hread
  change 14 ≤ finals.length + traceCount isQNonZero 4 m post
  omega

private def characterSpace : XorMod (Nat → Bool) where
  zero := fun _ => false
  add x y := fun j => bxor (x j) (y j)
  add_zero x := by funext j; exact bxor_false _
  zero_add x := by funext j; exact false_bxor _
  add_comm x y := by funext j; exact bxor_comm _ _
  add_assoc x y z := by funext j; exact bxor_assoc _ _ _
  add_self x := by funext j; exact bxor_self _

private theorem map_comb (project : QuadForm → Nat → Bool)
    (hz : project qZero = characterSpace.zero)
    (ha : ∀ q r, project (qAdd q r) = characterSpace.add (project q) (project r))
    (forms : List QuadForm) (mask : Nat) :
    project (comb quadXorMod forms mask) = comb characterSpace (forms.map project) mask := by
  induction forms generalizing mask with
  | nil => exact hz
  | cons q qs ih =>
    simp only [List.map_cons, comb]
    split
    · change project (qAdd q (comb quadXorMod qs (mask / 2))) = _
      rw [ha, ih]
    · exact ih _

/-- An exact quotient certificate may annihilate the actual suffix wedges,
    including when their operands span the entire linear space. Independent
    projected outputs each require one paid suffix read. -/
theorem exact_quotient_reads (p : Program) (post : List Inst) (threshold : Nat)
    {m f : Mem} {c cf : Nat}
    (hr : runOps m c post = some (f, cf))
    (hc : collectOutputs f cf p.outputs = some (expectedMatmulOutputs 4, p.cost))
    (hd : ∀ a v, memGet m a = some v → ValidDeg v)
    (free targets : List QuadForm)
    (hfree : ∀ a ∈ qLiveExactBefore m post p.outputs, ∀ v, memGet m a = some v →
      (a ≤ threshold ∨ (a ∈ p.outputs ∧ a ∉ post.map instDst)) →
      InSpan quadXorMod free (qOfPoly v))
    (htargets : ∀ q ∈ targets, InSpan quadXorMod ((finList 16).map cOutIdx) q)
    (project : QuadForm → Nat → Bool)
    (hz : ∀ j, project qZero j = false)
    (ha : ∀ j q r, project (qAdd q r) j = bxor (project q j) (project r j))
    (hkill : ∀ g ∈ free ++ (collectEssMulWedgesExact m post p.outputs).map
      (fun w => wedge w.1 w.2), ∀ j, project g j = false)
    (hpiv : ∀ i j, i < targets.length → j < targets.length →
      project (nthDef qZero targets i) j = (i == j)) :
    targets.length ≤ traceCount isQNonZero threshold m post := by
  obtain ⟨forms, hcount, hcover⟩ := paid_generator_cover p post threshold m free hfree
  let products := (collectEssMulWedgesExact m post p.outputs).map (fun w => wedge w.1 w.2)
  let all := (free ++ forms) ++ products
  have hspan : ∀ q ∈ targets, InSpan quadXorMod all q := by
    intro q hq
    apply inSpan_mono quadXorMod _ _ (htargets q hq)
    intro g hg
    obtain ⟨idx, _, rfl⟩ := List.mem_map.mp hg
    obtain ⟨hlen, _, hout⟩ := collectOutputs_props p.outputs hc
    rw [expectedMatmulOutputs4_len] at hlen
    have hi : idx.val < p.outputs.length := by rw [hlen]; exact idx.isLt
    have hq : qOfPoly (nthDef [] (expectedMatmulOutputs 4) idx.val) = cOutIdx idx := by
      have he : idx.val = 4 * (idx.val / 4) + idx.val % 4 := by omega
      conv => lhs; rw [he]
      exact qOfPoly_expected ⟨idx.val / 4, by omega⟩ ⟨idx.val % 4, by omega⟩
    rw [← hq]
    exact essMulWedgesExact_span_from_quads post m f c cf p.outputs _ hr hd hcover
      _ (nthDef_mem 0 p.outputs _ hi) _ (hout _ hi)
  have hproj : ∀ q ∈ targets, InSpan characterSpace (forms.map project) (project q) := by
    intro q hq
    obtain ⟨mask, hm, hcomb⟩ := hspan q hq
    have hmap : InSpan characterSpace (all.map project) (project q) := by
      refine ⟨mask, by simpa using hm, ?_⟩
      rw [← map_comb project (funext hz) (fun u v => funext fun j => ha j u v), hcomb]
    apply inSpan_mono characterSpace _ _ hmap
    intro x hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hf | hpaid
      · rw [show project g = characterSpace.zero from funext (hkill g (List.mem_append_left products hf))]
        exact inSpan_zero characterSpace _
      · exact inSpan_mem characterSpace _ (List.mem_map.mpr ⟨g, hpaid, rfl⟩)
    · rw [show project g = characterSpace.zero from funext (hkill g (List.mem_append_right free hg))]
      exact inSpan_zero characterSpace _
  have hp := pivots_le_length characterSpace (forms.map project) (targets.map project)
    (fun j x => x j) (fun _ => rfl) (fun _ _ _ => rfl) (by
      intro i j hi hj
      simp only [List.length_map] at hi hj
      have mapped : ∀ (qs : List QuadForm) i,
          nthDef (project qZero) (qs.map project) i = project (nthDef qZero qs i) := by
        intro qs
        induction qs with
        | nil => intro i; cases i <;> rfl
        | cons q qs ih =>
          intro i
          cases i with
          | zero => rfl
          | succ i => exact ih i
      rw [show characterSpace.zero = project qZero from (funext hz).symm, mapped]
      exact hpiv i j hi hj) (by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      exact hproj q hq)
  simp only [List.length_map] at hp
  omega

end Matmul4x4.Proofs.SuffixQuotient
