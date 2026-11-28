from pathlib import Path

proofs = Path("candidate/lean/Matmul4x4/Proofs")
prog = proofs / "Cap448FamilyProgram.lean"
old = next(Path("..").glob("attempt_0203_*/candidate/lean/Matmul4x4/Proofs/Cap448FamilyProgram.lean")).read_text()
text = old.replace("import Matmul4x4.Proofs.Cap448FamilyCounts", "import Matmul4x4.Proofs.Cap448FamilyCounts\nimport Matmul4x4.Proofs.MixedSupply")
marker = "/-- Every program"
arithmetic = """def Removed (p c d : Nat) : Prop :=
  (p = 36 ∧ c = 0 ∧ d = 51) ∨ (p = 36 ∧ c = 1 ∧ d = 52) ∨
  (p = 40 ∧ c = 2 ∧ d = 44)

private theorem arrival_refutes (c n₀ n₁ n₄ m q t p q₁ e r d H D clean mix : Nat)
    (touch1 : 31 ≤ c+n₁) (touch4 : 28 ≤ c+n₄)
    (exit4 : 12 ≤ e) (spill : 13 ≤ q+e)
    (reserve0 : n₀+3*p+d+32 ≤ t) (reserve1 : p+2*d+32 ≤ 2*q₁)
    (cap : n₁+n₄+m+q+t+p+q₁+e+r ≤ 387)
    (incidence : c+(c+3)/4+120 ≤ H)
    (hall9 : 2*H+76 ≤ 3*c+2*n₀+4*p+2*r+2*d)
    (cover4 : D ≤ n₁+m+d+4) (cover9 : D+22 ≤ c+n₁+r+d)
    (combined9 : 2*D ≤ c+n₀+r+2*d+10)
    (overlap : q ≤ 2 → 96 ≤ 3*n₄+m+q+2*(q-1))
    (finals : q ≤ 2 → TwoFinalCuts.loss q ≤ n₄+m)
    (visibility : (p ≤ 38 ∨ 4*p < 152+3*clean+(clean+3)/4) →
      485+5*clean ≤ 4*D+8*p)
    (raw : 32+2*D+mix ≤ clean+2*(4+m+n₀+d))
    (mask : 32+2*D+mix ≤ clean+2*(4+m+n₀+(2^mix-1))) :
    ¬ Removed p c D := by
  intro gone
  rcases gone with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · have vis := visibility (Or.inl (by decide))
    have mixBound : mix ≤ 1 := by omega
    have cases : mix = 0 ∨ mix = 1 := by omega
    rcases cases with rfl | rfl <;> simp at mask <;> omega
  · have vis := visibility (Or.inl (by decide))
    have mixBound : mix ≤ 2 := by omega
    have cases : mix = 0 ∨ mix = 1 ∨ mix = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> simp at mask <;> omega
  · have cl : clean ≤ 2 := by
      by_contra! high
      have vis := visibility (Or.inr (by omega))
      omega
    have cases : q = 0 ∨ q = 1 ∨ q = 2 ∨ 3 ≤ q := by omega
    rcases cases with rfl | rfl | rfl | many
    · have fin := finals (by decide)
      have ov := overlap (by decide)
      simp [TwoFinalCuts.loss] at fin
      omega
    · have fin := finals (by decide)
      have ov := overlap (by decide)
      simp [TwoFinalCuts.loss] at fin
      omega
    · have fin := finals (by decide)
      have ov := overlap (by decide)
      simp [TwoFinalCuts.loss] at fin
      omega
    · omega

"""
text = text.replace(marker, arithmetic + marker).replace(
"Cap448FamilyCounts.Family ws.length freq.length (SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd) := by",
"""Cap448FamilyCounts.Family ws.length freq.length (SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd) ∧
      ¬ Removed ws.length freq.length (SaturatedLeafRows.distinctCount ws Prod.fst Prod.snd) := by""")
start = text.index("  refine ⟨frequent,hnd,hfreq,?_⟩")
end = text.index("\nend Matmul4x4", start)
existing = text[start:end].replace("  refine ⟨frequent,hnd,hfreq,?_⟩\n", "")
text = text[:start] + """  refine ⟨frequent,hnd,hfreq,?_,?_⟩
  ·""" + "".join("\n  " + line if i else " " + line.strip()
                 for i, line in enumerate(existing.splitlines())) + """
  · obtain ⟨clean, _, vis, mask, raw⟩ := MixedSupply.program_budget 4 p hv
    apply arrival_refutes frequent.length (traceNonMulQZero 0 initMem p.ops)
      (traceNonMulQZero 1 initMem p.ops) (traceNonMulQZero 4 initMem p.ops)
      (traceMulQZero 4 initMem p.ops) (traceCount isQNonZero 4 initMem p.ops)
      (opsReadsAbove 0 p) prod (traceCount isQNonZero 1 initMem p.ops)
      (exitReadsAbove 4 p) r₉ cancels H vertices clean (MixedSupply.mixed initMem p.ops)
    · exact htouched 1
    · exact htouched 4
    · exact hexit4
    · dsimp only [initMem] at *; omega
    · exact hqreserve
    · dsimp only [prod, cancels, initMem] at hreserve ⊢; omega
    · omega
    · exact hI
    · dsimp only [prod, cancels, initMem, H, r₉] at hhallS9 hbudget9 ⊢; omega
    · dsimp only [initMem,cancels] at bound4 ⊢; omega
    · dsimp only [initMem,cancels,r₉] at hbudget9 bound9 ⊢; omega
    · dsimp only [initMem,cancels,r₉] at hbudget9 both ⊢; omega
    · exact hoverlap
    · exact htwo
    · exact vis
    · exact raw
    · exact mask
""" + text[end:]
prog.write_text(text)
