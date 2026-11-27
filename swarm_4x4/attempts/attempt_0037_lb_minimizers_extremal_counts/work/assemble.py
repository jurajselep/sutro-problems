from pathlib import Path

proofs = Path("candidate/lean/Matmul4x4/Proofs")
base = (proofs / "FourUse.lean").read_text()
start = base.index("theorem qLiveExact_joint_telescoping")
end = base.index("theorem traceQNonZero_1_ge_31", start)
tel = base[start:end]
tel = tel.replace("qLiveExact_joint_telescoping", "qLive_weighted_telescoping")
tel = tel.replace("qLiveExactBefore mem ops outLive", "qLiveBefore ops outLive")
tel = tel.replace("qLiveExactBefore mem' rest outLive", "qLiveBefore rest outLive")
tel = tel.replace("qLiveExactBefore", "qLiveBefore")
tel = tel.replace("collectEssMulWedgesExact", "collectEssMulWedges")
tel = tel.replace("stepQLiveExact mem mem'", "stepQLive")
tel = tel.replace("      lowPot mem", "      2 * lowPot mem", 1)
tel = tel.replace("        (collectEssMulWedges", "        2 * (collectEssMulWedges", 1)
tel = tel.replace("        sumList recHighCost", "        2 * sumList recHighCost", 1)
tel = tel.replace("        lowPot finalMem outLive + 2 * traceCount", "        2 * lowPot finalMem outLive + traceCount isQNonZero 0 mem ops + 2 * traceCount", 1)
begin = tel.index("          unfold stepQLiveExact")
finish = tel.index("        dsimp only [liveAfter] at hstep_copy", begin)
tel = tel[:begin] + """          change lowPot mem (if decide (d ∈ liveAfter) then
            s :: liveAfter.filter (fun a => decide (a ≠ d)) else liveAfter) ≤ lowPot mem' liveAfter
          by_cases hd_in : d ∈ liveAfter
          · rw [if_pos (decide_eq_true hd_in)]
            exact single_src_lowPot_le mem mem' d s vs vs liveAfter hd_in hm hmd
              (fun a had => stepInst_other_eq hs had) id
          · rw [if_neg (fun h => hd_in (of_decide_eq_true h))]
            apply noDup_sublist_le 0 (noDup_filter _ (noDup_dedupNat _))
            intro a ha
            obtain ⟨hadup, hlow⟩ := mem_filter_imp _ ha
            have halive : a ∈ liveAfter := (mem_dedupNat liveAfter).mp hadup
            have had : a ≠ d := fun he => hd_in (he ▸ halive)
            have hlow_a : isLowCell mem a := of_decide_eq_true hlow
            have hlow_a' : isLowCell mem' a := by
              unfold isLowCell at *
              rw [stepInst_other_eq hs had]
              exact hlow_a
            exact mem_filter_of _ hadup (decide_eq_true hlow_a')
""" + tel[finish:]
tel = tel.replace("add_sub_exact_step", "add_sub_weighted_step")
for op in ("add", "sub"):
    begin = tel.index(f"        have hlb_eq : stepQLive (.{op}")
    end = tel.index("        rw [← hlb_eq] at hstep", begin)
    tel = tel[:begin] + f"""        have hlb_eq : stepQLive (.{op} d s1 s2) liveAfter =
            (if decide (d ∈ liveAfter) then s1 :: s2 :: liveAfter.filter (fun a => decide (a ≠ d))
              else liveAfter) := rfl
""" + tel[end:]
step = Path("work/WeightedStep.lean").read_text()
Path("work/Weighted.lean").write_text(step.replace("end Matmul4x4.Proofs.FourUse", tel + "end Matmul4x4.Proofs.FourUse"))
