import Matmul4x4.Proofs.LoomisWhitney

namespace Matmul4x4.Proofs.FirstLowWrite

open Matmul4x4.Spec Matmul4x4.Proofs Matmul4x4.Proofs.Pigeonhole
  Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.TierDecomp Matmul4x4.Proofs.SpaceTime
  Matmul4x4.Proofs.FourUse Classical

private def Absent (u : Fin 32) (mem : Mem) : Prop :=
  ∀ a v, memGet mem a = some v → lOfPoly v u = false

private def PairZero (u v : Fin 32) (mem : Mem) : Prop :=
  ∀ a p, memGet mem a = some p → qOfPoly p u v = false

private theorem read_gap (mem : Mem) (xs : List Nat) {a : Nat} {p : Poly}
    (ha : a ∈ xs) (hm : memGet mem a = some p) (hq : isQZero p) (hp : 0 < a) (hl : a ≤ 4) :
    readPredCount isQZero 4 mem xs < readPredCount isQZero 0 mem xs := by
  induction xs with
  | nil => simp at ha
  | cons b bs ih =>
    have hb := readPredCount_mono (P := isQZero) (show 0 ≤ 4 by decide) mem [b]
    have ht := readPredCount_mono (P := isQZero) (show 0 ≤ 4 by decide) mem bs
    have split (s : Nat) : readPredCount isQZero s mem (b :: bs) =
        readPredCount isQZero s mem [b] + readPredCount isQZero s mem bs := by
      simp [readPredCount, sumList]
    rw [split 0, split 4]
    rcases List.mem_cons.mp ha with rfl | ha
    · have h0 : readPredCount isQZero 0 mem [a] = 1 := by
        simp [readPredCount, sumList, hm, hq, hp]
      have h4 : readPredCount isQZero 4 mem [a] = 0 := by
        simp [readPredCount, sumList, hm, Nat.not_lt.mpr hl]
      omega
    · have := ih ha
      omega

private theorem high_read (mem : Mem) (xs : List Nat) {a : Nat} {p : Poly}
    (ha : a ∈ xs) (hm : memGet mem a = some p) (hq : isQZero p)
    (hzero : readPredCount isQZero 4 mem xs = 0) : a ≤ 4 := by
  induction xs with
  | nil => simp at ha
  | cons b bs ih =>
    simp only [readPredCount, sumList_cons] at hzero
    rcases List.mem_cons.mp ha with rfl | ha
    · apply Classical.byContradiction
      intro h
      rw [hm] at hzero
      dsimp only [] at hzero
      rw [b2n_decide_pos (show a > 4 ∧ isQZero p from ⟨by omega, hq⟩)] at hzero
      omega
    · apply ih ha
      change _ + readPredCount isQZero 4 mem bs = 0 at hzero
      omega

private theorem no_lin_at_write {mem next : Mem} {c c' : Nat} {op : Inst} {u : Fin 32}
    (hs : stepInst mem c op = some (next,c'))
    (hd : ∀ a p, memGet mem a = some p → ValidDeg p)
    (hn : ∀ a ∈ instSrcs op, ∀ p, memGet mem a = some p →
      isMulInst op = false → lOfPoly p u = false) :
    ∀ p, memGet next (instDst op) = some p → lOfPoly p u = false := by
  intro p hp
  cases op with
  | copy d s =>
    obtain ⟨x, hx, rfl⟩ := stepInst_copy_inv hs
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hp
    subst p
    exact hn s (by simp [instSrcs]) x hx rfl
  | add d s t =>
    obtain ⟨x,y,hx,hy,rfl⟩ := stepInst_add_inv hs
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hp
    subst p
    rw [lOfPoly_polyAdd]
    change bxor _ _ = false
    rw [hn s (by simp [instSrcs]) x hx rfl, hn t (by simp [instSrcs]) y hy rfl]
    rfl
  | sub d s t =>
    obtain ⟨x,y,hx,hy,rfl⟩ := stepInst_sub_inv hs
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hp
    subst p
    rw [lOfPoly_polySub]
    change bxor _ _ = false
    rw [hn s (by simp [instSrcs]) x hx rfl, hn t (by simp [instSrcs]) y hy rfl]
    rfl
  | mul d s t =>
    obtain ⟨x,y,z,hx,hy,hz,rfl⟩ := stepInst_mul_inv hs
    simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hp
    subst p
    rw [(polyMulChecked_props (hd s x hx) (hd t y hy) hz).2.1]
    rfl

private theorem pair_step {mem next : Mem} {c c' : Nat} {op : Inst} {u v : Fin 32}
    (hs : stepInst mem c op = some (next,c'))
    (hd : ∀ a p, memGet mem a = some p → ValidDeg p)
    (hq : PairZero u v mem)
    (hside : Absent u mem ∨
      ∀ a ∈ instSrcs op, ∀ p, memGet mem a = some p →
        isMulInst op = true → isQZero p → lOfPoly p v = false) :
    PairZero u v next := by
  intro a p hp
  by_cases ha : a = instDst op
  · subst a
    cases op with
    | copy d s =>
      obtain ⟨x,hx,rfl⟩ := stepInst_copy_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hp
      subst p
      exact hq s x hx
    | add d s t =>
      obtain ⟨x,y,hx,hy,rfl⟩ := stepInst_add_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hp
      subst p
      rw [qOfPoly_polyAdd]
      change bxor _ _ = false
      rw [hq s x hx, hq t y hy]
      rfl
    | sub d s t =>
      obtain ⟨x,y,hx,hy,rfl⟩ := stepInst_sub_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hp
      subst p
      rw [qOfPoly_polySub]
      change bxor _ _ = false
      rw [hq s x hx, hq t y hy]
      rfl
    | mul d s t =>
      obtain ⟨x,y,z,hx,hy,hz,rfl⟩ := stepInst_mul_inv hs
      simp only [instDst, memGet_memSet_eq, Option.some.injEq] at hp
      subst p
      obtain ⟨_,_,hw,hqz⟩ := polyMulChecked_props (hd s x hx) (hd t y hy) hz
      by_cases hh : isQZero z
      · rw [hh]; rfl
      · obtain ⟨hqx,hqy⟩ := hqz hh
        rw [hw]
        rcases hside with hab | hlow
        · simp [wedge, hab s x hx, hab t y hy, bxor_false]
        · simp [wedge, bxor_false, hlow s (by simp [instSrcs]) x hx rfl hqx,
            hlow t (by simp [instSrcs]) y hy rfl hqy]
  · rw [stepInst_other_eq hs ha] at hp
    exact hq a p hp


private def Low (a : Nat) : Prop := 0 < a ∧ a ≤ 4

private def Early (ks : List Nat) (mem : Mem) : Prop :=
  (∀ a, Low a → memGet mem a = memGet (List.zip ks (symbolicInputs 4)) a) ∧
  (∀ u : Fin 32, Low (nthDef 0 ks u.val) → invU u (nthDef 0 ks u.val) mem) ∧
  (∀ u v : Fin 32, Low (nthDef 0 ks u.val) → 4 < nthDef 0 ks v.val → PairZero u v mem)

private def Late (ks : List Nat) (mem : Mem) : Prop :=
  ∃ u : Fin 32, Low (nthDef 0 ks u.val) ∧ Absent u mem ∧
    ∀ v : Fin 32, 4 < nthDef 0 ks v.val → PairZero u v mem

private theorem preserve (ks : List Nat) (hsize : ks.length = 32)
    (hfull : ∀ a, Low a → a ∈ ks) (ops : List Inst)
    {mem finalMem : Mem} {cost finalCost : Nat}
    (hr : runOps mem cost ops = some (finalMem, finalCost))
    (hd : ∀ a p, memGet mem a = some p → ValidDeg p)
    (hn : traceNonMulQZero 0 mem ops = traceNonMulQZero 4 mem ops)
    (hm : traceMulQZero 4 mem ops = 0)
    (hstate : Early ks mem ∨ Late ks mem) :
    Early ks finalMem ∨ Late ks finalMem := by
  induction ops generalizing mem cost with
  | nil =>
    simp [runOps] at hr
    obtain ⟨rfl, rfl⟩ := hr
    exact hstate
  | cons op ops ih =>
    unfold runOps at hr
    cases hs : stepInst mem cost op with
    | none => simp [hs] at hr
    | some step =>
      obtain ⟨next, nextCost⟩ := step
      simp only [hs] at hr
      obtain ⟨_, hs0⟩ := stepInst_zero_of_some hs
      simp only [traceNonMulQZero, traceMulQZero, hs0] at hn hm
      have ht := traceNonMulQZero_mono (show 0 ≤ 4 by decide) ops next
      have hsle := readPredCount_mono (P := isQZero) (show 0 ≤ 4 by decide) mem (instSrcs op)
      have hrest : traceNonMulQZero 0 next ops = traceNonMulQZero 4 next ops := by
        cases hb : isMulInst op <;> simp only [hb, Bool.false_eq_true, ite_false, ite_true] at hn <;> omega
      have hmrest : traceMulQZero 4 next ops = 0 := by omega
      have hnon : ∀ a ∈ instSrcs op, ∀ p, memGet mem a = some p →
          isMulInst op = false → isQZero p → ¬ Low a := by
        intro a ha p hp hkind hq hlow
        have gap := read_gap mem (instSrcs op) ha hp hq hlow.1 hlow.2
        simp [hkind] at hn
        omega
      have hmul : ∀ a ∈ instSrcs op, ∀ p, memGet mem a = some p →
          isMulInst op = true → isQZero p → a ≤ 4 := by
        intro a ha p hp hkind hq
        simp [hkind] at hm
        exact high_read mem _ ha hp hq (by omega)
      apply ih hr (stepInst_preserves_validDeg hd hs) hrest hmrest
      rcases hstate with ⟨hsame, hinv, hcoeff⟩ | ⟨u, hu, hab, hcoeff⟩
      · have hwrite (u : Fin 32) (hu : Low (nthDef 0 ks u.val)) :
            ∀ p, memGet next (instDst op) = some p → lOfPoly p u = false := by
          apply no_lin_at_write hs hd
          intro a ha p hp hkind
          cases hl : lOfPoly p u
          · rfl
          · obtain ⟨he, hq⟩ := hinv u hu a p hp hl
            exact False.elim (hnon a ha p hp hkind hq (he ▸ hu))
        have hpair (u v : Fin 32) (hu : Low (nthDef 0 ks u.val)) (hv : 4 < nthDef 0 ks v.val) :
            PairZero u v next := by
          apply pair_step hs hd (hcoeff u v hu hv)
          right
          intro a ha p hp hkind hq
          have ha4 := hmul a ha p hp hkind hq
          have hpos := (stepInst_srcs_pos hs).2 a ha |>.1
          have hinit := hp
          rw [hsame a ⟨by omega, ha4⟩] at hinit
          cases hl : lOfPoly p v
          · rfl
          · have he := (invU_initMem ks hsize v a p hinit hl).1
            omega
        by_cases hw : Low (instDst op)
        · right
          obtain ⟨idx, hidx, he⟩ := exists_nthDef_of_mem 0 ks (hfull _ hw)
          let u : Fin 32 := ⟨idx, by omega⟩
          have hu : Low (nthDef 0 ks u.val) := he ▸ hw
          refine ⟨u, hu, ?_, fun v => hpair u v hu⟩
          intro a p hp
          by_cases ha : a = instDst op
          · subst a
            exact hwrite u hu p hp
          · rw [stepInst_other_eq hs ha] at hp
            cases hl : lOfPoly p u
            · rfl
            · exact False.elim (ha ((hinv u hu a p hp hl).1.trans he))
        · left
          refine ⟨?_, ?_, hpair⟩
          · intro a ha
            have hne : a ≠ instDst op := fun he => hw (he ▸ ha)
            exact (stepInst_other_eq hs hne).trans (hsame a ha)
          · intro u hu a p hp hl
            by_cases ha : a = instDst op
            · subst a
              rw [hwrite u hu p hp] at hl
              cases hl
            · rw [stepInst_other_eq hs ha] at hp
              exact hinv u hu a p hp hl
      · right
        refine ⟨u, hu, ?_, fun v hv => pair_step hs hd (hcoeff v hv) (Or.inl hab)⟩
        intro a p hp
        by_cases ha : a = instDst op
        · subst a
          exact no_lin_at_write hs hd (fun b _ q hq _ => hab b q hq) p hp
        · rw [stepInst_other_eq hs ha] at hp
          exact hab a p hp


-- Index zero selects the input itself. Indices one through four select the
-- opposite matrix row or column in the matching contraction panel.
private def panel (u : Fin 32) (t : Fin 5) : Fin 32 :=
  if t.val = 0 then u
  else if u.val < 16 then ⟨16 + 4 * (u.val % 4) + (t.val - 1), by omega⟩
  else ⟨4 * (t.val - 1) + ((u.val - 16) / 4), by omega⟩

private def row (u : Fin 32) (t : Fin 5) : Fin 4 :=
  if _h : u.val < 16 then ⟨u.val / 4, by omega⟩ else ⟨t.val - 1, by omega⟩

private def col (u : Fin 32) (t : Fin 5) : Fin 4 :=
  if u.val < 16 then ⟨t.val - 1, by omega⟩ else ⟨u.val % 4, by omega⟩

private theorem panel_inj_all :
    (finList 32).all (fun u => (finList 5).all (fun s => (finList 5).all (fun t =>
      !(panel u s == panel u t) || s == t))) = true := by decide

private theorem panel_inj (u : Fin 32) (s t : Fin 5) (h : panel u s = panel u t) : s = t := by
  have hall := forall_fin_of_all _ (forall_fin_of_all _ (forall_fin_of_all _ panel_inj_all u) s) t
  simp [h] at hall
  exact hall

private theorem panel_has_coefficient :
    (finList 32).all (fun u => (finList 5).all (fun t =>
      t.val == 0 || cOut (row u t) (col u t) u (panel u t))) = true := by decide

private theorem high_partner (ks : List Nat) (hsize : ks.length = 32)
    (hpos : ∀ a ∈ ks, a ≥ 1) (hnd : NoDup ks) (u : Fin 32)
    (hu : Low (nthDef 0 ks u.val)) :
    ∃ v : Fin 32, 4 < nthDef 0 ks v.val ∧ ∃ i j : Fin 4, cOut i j u v = true := by
  have high : ∃ t : Fin 5, 4 < nthDef 0 ks (panel u t).val := by
    apply Classical.byContradiction
    intro h
    have impossible : 5 ≤ 4 := by
      apply inj_le 4 5 (fun t => if ht : t < 5 then
        nthDef 0 ks (panel u ⟨t, ht⟩).val - 1 else 0)
      · intro t ht
        simp only [dite_eq_left ht]
        have hb := hpos _ (nthDef_mem 0 ks (panel u ⟨t, ht⟩).val (by
          have := (panel u ⟨t, ht⟩).isLt
          omega))
        have hh (r : Fin 5) : nthDef 0 ks (panel u r).val ≤ 4 := by
          apply Classical.byContradiction
          intro hn
          exact h ⟨r, by omega⟩
        have := hh ⟨t, ht⟩
        omega
      · intro s t hs ht he
        simp only [dite_eq_left hs, dite_eq_left ht] at he
        have hls : (panel u ⟨s, hs⟩).val < ks.length := by rw [hsize]; exact Fin.isLt _
        have hlt : (panel u ⟨t, ht⟩).val < ks.length := by rw [hsize]; exact Fin.isLt _
        have hps := hpos _ (nthDef_mem 0 ks _ hls)
        have hpt := hpos _ (nthDef_mem 0 ks _ hlt)
        have hv := nthDef_inj_of_noDup 0 ks hnd _ _ hls hlt (by omega)
        exact congrArg Fin.val (panel_inj u _ _ (Fin.ext hv))
    omega
  obtain ⟨t, ht⟩ := high
  have ht0 : t.val ≠ 0 := by
    intro he
    rw [show panel u t = u by simp [panel, he]] at ht
    exact Nat.not_lt_of_ge hu.2 ht
  refine ⟨panel u t, ht, row u t, col u t, ?_⟩
  have hall := forall_fin_of_all _ (forall_fin_of_all _ panel_has_coefficient u) t
  simpa [ht0] using hall

private theorem full_low (ks : List Nat) (hsize : ks.length = 32)
    (hpos : ∀ a ∈ ks, a ≥ 1) (hnd : NoDup ks) (hcount : countGt 4 ks ≤ 28) :
    ∀ a, Low a → a ∈ ks := by
  intro a ha
  apply Classical.byContradiction
  intro hn
  have hip := countGt_ge_sub 4 (a :: ks) (fun b hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha.1
    · exact hpos b hb) ⟨hn, hnd⟩
  simp only [countGt, sumList_cons, List.length_cons, hsize,
    b2n_decide_neg (Nat.not_lt_of_ge ha.2), Nat.zero_add] at hip
  exact (show ¬ 29 ≤ countGt 4 ks by omega) hip

/-- Every valid program uses at least 29 nonmultiplication reads of
    quadratically zero values or reads such a value above address four in
    a multiplication. -/
theorem nonMulZero_ge_29_or_mulFour_pos (p : Program) (hv : ValidMatmul4x4 p) :
    let mem := List.zip p.inputs (symbolicInputs 4)
    29 ≤ traceNonMulQZero 0 mem p.ops ∨ 1 ≤ traceMulQZero 4 mem p.ops := by
  obtain ⟨hlen, hpos, hnd, finalMem, cost, hrun, hout⟩ := unpack_valid p hv
  let mem := List.zip p.inputs (symbolicInputs 4)
  change 29 ≤ traceNonMulQZero 0 mem p.ops ∨ 1 ≤ traceMulQZero 4 mem p.ops
  apply Classical.byContradiction
  intro h
  have hn : traceNonMulQZero 0 mem p.ops ≤ 28 := by
    have := fun hh => h (Or.inl hh)
    omega
  have hm : traceMulQZero 4 mem p.ops = 0 := by
    have := fun hh => h (Or.inr hh)
    omega
  have hfour := four_nonMul_add_mul_4_ge_112 p hlen hpos hnd hrun hout
  have hmono := traceNonMulQZero_mono (show 0 ≤ 4 by decide) p.ops mem
  change 112 ≤ 4 * traceNonMulQZero 4 mem p.ops + traceMulQZero 4 mem p.ops at hfour
  have he : traceNonMulQZero 0 mem p.ops = traceNonMulQZero 4 mem p.ops := by omega
  let xs := p.inputs.filter (fun a => decide (4 < a))
  have hgt (a : Nat) (ha : a ∈ xs) : 4 < a :=
    of_decide_eq_true (mem_filter_imp _ ha).2
  have hnxs := noDup_filter (fun a => decide (4 < a)) hnd
  have hmhit := sumList_mulHits_le 4 p.ops hnxs hgt mem
  have hnhit := sumList_nonMulHits_le 4 p.ops hnxs hgt mem
  change sumList (fun a => traceMulQZHits a mem p.ops) xs ≤ traceMulQZero 4 mem p.ops at hmhit
  change sumList (fun a => traceNonMulQZHits a mem p.ops) xs ≤ traceNonMulQZero 4 mem p.ops at hnhit
  have each (a : Nat) (ha : a ∈ xs) : 1 ≤ traceNonMulQZHits a mem p.ops := by
    have hs := sumList_le
      (fun b => if b = a then traceMulQZHits a mem p.ops else 0)
      (fun b => traceMulQZHits b mem p.ops) xs
      (fun b _ => by split <;> rename_i hh <;> simp [hh])
    have single : ∀ ys : List Nat, a ∈ ys →
        traceMulQZHits a mem p.ops ≤
          sumList (fun b => if b = a then traceMulQZHits a mem p.ops else 0) ys := by
      intro ys hy
      induction ys with
      | nil => simp at hy
      | cons b bs ih =>
        simp only [sumList_cons]
        rcases List.mem_cons.mp hy with rfl | hh
        · simp
        · have := ih hh
          omega
    have hzero := single xs ha
    have hin := (mem_filter_imp _ ha).1
    obtain ⟨idx, hidx, rfl⟩ := exists_nthDef_of_mem 0 p.inputs hin
    have hamp := input_4read_amplification p hlen hrun hout ⟨idx, by omega⟩
    change 4 ≤ 4 * traceNonMulQZHits (nthDef 0 p.inputs idx) mem p.ops +
      traceMulQZHits (nthDef 0 p.inputs idx) mem p.ops at hamp
    omega
  have hsum := sumList_le (fun _ : Nat => 1) _ xs each
  rw [sumList_const] at hsum
  have hlenxs : xs.length = countGt 4 p.inputs := filter_gt_len_eq_countGt 4 p.inputs
  have hfull := full_low p.inputs hlen hpos hnd (by omega)
  have hd (a : Nat) (v : Poly) (hv : memGet mem a = some v) :=
    initMem_validDeg_and_qZero p.inputs a v hv
  have hinit : Early p.inputs mem :=
    ⟨fun _ _ => rfl, fun u _ => invU_initMem p.inputs hlen u, fun _ _ _ _ a v hav => by
      rw [(hd a v hav).2]; rfl⟩
  have hfin := preserve p.inputs hlen hfull p.ops hrun (fun a v hav => (hd a v hav).1)
    he hm (Or.inl hinit)
  have hmissing : ∃ u : Fin 32, Low (nthDef 0 p.inputs u.val) ∧
      ∀ v : Fin 32, 4 < nthDef 0 p.inputs v.val → PairZero u v finalMem := by
    rcases hfin with ⟨_, _, hh⟩ | ⟨u, hu, _, hh⟩
    · obtain ⟨idx, hi, heq⟩ := exists_nthDef_of_mem 0 p.inputs (hfull 1 ⟨by decide, by decide⟩)
      let u : Fin 32 := ⟨idx, by omega⟩
      have hl : Low (nthDef 0 p.inputs u.val) := heq ▸ (⟨by decide, by decide⟩ : Low 1)
      exact ⟨u, hl, fun v => hh u v hl⟩
    · exact ⟨u, hu, hh⟩
  obtain ⟨u, hu, hh⟩ := hmissing
  obtain ⟨v, hv, i, j, hc⟩ := high_partner p.inputs hlen hpos hnd u hu
  obtain ⟨hlen_out, _, hget⟩ := collectOutputs_props p.outputs hout
  rw [expectedMatmulOutputs4_len] at hlen_out
  let idx := 4 * i.val + j.val
  have hidx : idx < p.outputs.length := by dsimp [idx]; omega
  have hq := hh v hv _ _ (hget idx hidx)
  rw [qOfPoly_expected i j] at hq
  rw [hc] at hq
  cases hq

end Matmul4x4.Proofs.FirstLowWrite
