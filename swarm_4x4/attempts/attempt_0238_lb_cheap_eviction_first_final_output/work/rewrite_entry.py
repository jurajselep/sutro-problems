from pathlib import Path

path = Path("candidate/lean/Matmul4x4/Proofs/LoomisWhitney.lean")
source = path.read_text()
a = source.index("theorem seg2_hybrid_span_with_scratch")
b = source.index("theorem seg2_hybrid_span (",a)
original = source[a:b]
head, proof = original.split(" := by\n",1)
extra = '''/-- Keep a single representative of each projected operand within this interval. -/
noncomputable def uniqueEntry {α : Type} : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then uniqueEntry xs else x :: uniqueEntry xs

theorem mem_uniqueEntry {α : Type} {x : α} {xs : List α} :
    x ∈ uniqueEntry xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : y ∈ ys
    · simp only [uniqueEntry, if_pos h, ih, List.mem_cons]
      exact ⟨Or.inr, fun ht => ht.elim (fun e => e ▸ h) id⟩
    · simp [uniqueEntry, h, ih]

theorem uniqueEntry_length_le {α : Type} (xs : List α) : (uniqueEntry xs).length ≤ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x ∈ xs <;> simp [uniqueEntry, h] <;> omega

noncomputable def intervalHybrids (S : Nat) (m : Mem) (ops : List Inst) :=
  uniqueEntry (scratchInitHyb S m ++ collectSeg2Hyb S m [] ops)

noncomputable def intervalLinears (S : Nat) (inputs : List Nat) (pre ops : List Inst)
    (m : Mem) :=
  let initial := List.zip inputs (symbolicInputs 4)
  let written := writtenAfter [] pre
  let entered := (inputs.filter (fun a => decide (a > S))).filter (fun a =>
    decide (traceUnwNonMulHits a m written ops + traceUnwMulHits a m written ops > 0))
  uniqueEntry (myFilterMap (fun a => (memGet initial a).map lOfPoly) entered ++
    collectSeg2WrQZ S m written [] ops)

theorem intervalHybrids_le (S : Nat) (m : Mem) (ops : List Inst) :
    (intervalHybrids S m ops).length ≤ S +
      (collectSeg2Hyb S m [] ops).length := by
  have h := uniqueEntry_length_le (scratchInitHyb S m ++ collectSeg2Hyb S m [] ops)
  rw [List.length_append] at h
  have hs := scratchInitHyb_len_le S m
  exact Nat.le_trans h (Nat.add_le_add_right hs _)

theorem intervalLinears_le (S : Nat) (inputs : List Nat) (pre ops : List Inst) (m : Mem) :
    let written := writtenAfter [] pre
    let inGtS := inputs.filter (fun a => decide (a > S))
    (intervalLinears S inputs pre ops m).length ≤
      sumList (fun a => b2n (decide (traceUnwNonMulHits a m written ops +
        traceUnwMulHits a m written ops > 0))) inGtS +
      (collectSeg2WrQZ S m written [] ops).length := by
  let written := writtenAfter [] pre
  let inGtS := inputs.filter (fun a => decide (a > S))
  let hit (a : Nat) := decide (traceUnwNonMulHits a m written ops + traceUnwMulHits a m written ops > 0)
  have hf : (inGtS.filter hit).length = sumList (fun a => b2n (hit a)) inGtS := by
    induction inGtS with
    | nil => rfl
    | cons x tl ih =>
      cases hx : hit x
      · rw [filter_cons_neg _ x tl hx, sumList_cons, hx, b2n_false, Nat.zero_add, ih]
      · rw [filter_cons_pos _ x tl hx, List.length_cons, sumList_cons, hx, b2n_true, ih]
        omega
  dsimp only
  unfold intervalLinears
  apply Nat.le_trans (uniqueEntry_length_le _)
  rw [List.length_append]
  apply Nat.add_le_add_right
  exact Nat.le_trans (myFilterMap_len_le _ _) hf.le

'''
newhead = head[:head.index('    let initMem')] + '''    let H := (intervalHybrids S mem_mid seg2).length
    let W := (intervalLinears S inputs seg1 seg2 mem_mid).length
    ∃ (q_eff : Nat) (gs2 : List LinVec) (qs2 : List QuadForm),
      q_eff ≤ H ∧
      qs2.length = q_eff ∧
      gs2.length + q_eff ≤ H + W ∧
      (∀ a v, memGet finalMem a = some v → ((1 ≤ a ∧ a ≤ S) ∨ a ∈ seg2.map instDst) →
        ∃ q_ext, InSpan quadXorMod qs2 q_ext ∧ ImInSpan gs2 (qAdd (qOfPoly v) q_ext)) ∧
      (∀ q l, (q, l) ∈ collectSeg2Hyb S mem_mid [] seg2 →
        ∃ q_ext, InSpan quadXorMod qs2 q_ext ∧ ImInSpan gs2 (qAdd q q_ext))'''
newhead = newhead.replace("seg2_hybrid_span_with_scratch","interval_entry_span")
proof = proof[:proof.index('  let qzAll')] + '''  let qzAll := intervalLinears S inputs seg1 seg2 mem_mid
  let hyb := intervalHybrids S mem_mid seg2
  let H := hyb.length
''' + proof[proof.index('  have hvd_mid'):]
proof = proof.replace('(fun x hx => List.mem_append_right _ hx)', '(fun x hx => mem_uniqueEntry.mpr (List.mem_append_right _ hx))',2)
proof = proof.replace('List.mem_append_left _ (mem_scratchInitHyb S mem_mid ha1 hle hm)',
                      'mem_uniqueEntry.mpr (List.mem_append_left _ (mem_scratchInitHyb S mem_mid ha1 hle hm))')
proof = proof.replace('                  apply List.mem_append_left\n                  exact mem_myFilterMap_of _ hsg2',
                      '                  apply mem_uniqueEntry.mpr\n                  apply List.mem_append_left\n                  exact mem_myFilterMap_of _ hsg2')
proof = proof.replace('    dsimp [q_eff, H, g2Pred, inGtS, written1, initMem] at hpart_H hH_le hqz_le hgslen ⊢',
                      '    change gs2.length + q_eff ≤ H + qzAll.length\n    dsimp [q_eff] at hpart_H hgslen ⊢')
proof = proof.replace('have hh : (q,l) ∈ hyb := List.mem_append_right _ h',
                      'have hh : (q,l) ∈ hyb := mem_uniqueEntry.mpr (List.mem_append_right _ h)')
wrapper = ''' := by
  obtain ⟨q, gs, qs, hq, he, hg, hm, hr⟩ := interval_entry_span S inputs seg1 seg2 hrun1 hrun2
  have hh := intervalHybrids_le S mem_mid seg2
  have hw := intervalLinears_le S inputs seg1 seg2 mem_mid
  have hc := collectSeg2WrQZ_len_le S seg2 mem_mid (writtenAfter [] seg1) []
  dsimp only at hq hg hw ⊢
  exact ⟨q, gs, qs, by omega, he, by omega, hm, hr⟩

'''
path.write_text(source[:a]+extra+newhead+' := by\n'+proof+head+wrapper+source[b:])
