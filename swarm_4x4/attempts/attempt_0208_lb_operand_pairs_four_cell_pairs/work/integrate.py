from pathlib import Path
import re
proofs=Path("candidate/lean/Matmul4x4/Proofs")
base=proofs.joinpath("SurplusCounts.lean").read_text()
sig=base[base.index("theorem counts ("):].split("    : False := by",1)[0]
names="c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d H G"
premises=re.findall(r"^    \((\w+) :",sig,flags=re.M)
retpremises=re.findall(r"^    \((\w+) :",Path("work/return_signature.txt").read_text(),flags=re.M)
assert set(retpremises).issubset(premises)
def args(ps,change):
    return " ".join("(by omega)" if p in change else p for p in ps)
generic=(sig.replace("theorem counts (","theorem counts_with_allowance (extra : Nat) (hextra : extra ≤ 1) (")
         .replace("r₉ ≤ 385)", "r₉ ≤ 385 + extra)").replace("2*H + 24 ≤", "2*H + 24 + 4*extra ≤"))
generic+="    : False := by\n"
generic+="  by_cases hx : extra = 0\n"
generic+=f"  · exact SurplusCounts.counts {names} {args(premises,{'hcap','hl4'})}\n"
generic+="  · have hOne : extra = 1 := by omega\n"
generic+=f"    exact counts {names} {args(retpremises,{'hcap','hl4'})}\n\n"
p=proofs/"ReturnCounts.lean"
s=p.read_text().replace("import Matmul4x4.Proofs.TwoFinalCuts", "import Matmul4x4.Proofs.SurplusCounts")
s=s.replace("end Matmul4x4.Proofs.ReturnCounts",generic+"end Matmul4x4.Proofs.ReturnCounts")
p.write_text(s)
p=Path("candidate/lean/Matmul4x4/LowerBound.lean")
s=p.read_text()
s=s.replace("import Matmul4x4.Proofs.SurplusCounts", "import Matmul4x4.Proofs.ReturnCounts")
s=s.replace("theorem matmul_4x4_lower_bound (p : Program) (hv : ValidMatmul4x4 p) :\n    p.cost ≥ bestLBScore := by", """private theorem interval_cost (p : Program) (hv : ValidMatmul4x4 p) (extra : Nat)
    (hextra : extra ≤ 1)
    (hreturns : 2 * extra ≤ CheapScan.operandReturns 4 []
      (List.zip p.inputs (symbolicInputs 4)) p.ops) :
    447 + extra ≤ p.cost := by""")
s=s.replace("by_cases reached : 447 ≤ p.cost","by_cases reached : 447 + extra ≤ p.cost")
s=s.replace(" + r₉ ≤ 385 := by"," + r₉ ≤ 385 + extra := by")
s=s.replace("⟨hcombined4, hpaired4, hhall4⟩","⟨_, hpaired4, _⟩")
s=s.replace("  obtain ⟨hcombined9", """  have hhall4 := NearTierCovers.hall_reserve_returns 4 p hlen_in hrun hcol frequent hnd hfreq
  obtain ⟨hcombined9""")
s=s.replace("apply SurplusCounts.counts frequent.length", "apply ReturnCounts.counts_with_allowance extra hextra frequent.length")
s=s.replace("at hhall4 ⊢; omega", "at hhall4 hreturns ⊢; omega")
s=s.replace("end Matmul4x4.LowerBound", """theorem matmul_4x4_lower_bound (p : Program) (hv : ValidMatmul4x4 p) :
    p.cost ≥ bestLBScore :=
  interval_cost p hv 0 (by decide) (Nat.zero_le _)

/-- Two separate returns to the first four cells raise the lower bound by one. -/
theorem matmul_4x4_lower_bound_of_returns (p : Program) (hv : ValidMatmul4x4 p)
    (h : 2 ≤ CheapScan.operandReturns 4 [] (List.zip p.inputs (symbolicInputs 4)) p.ops) :
    448 ≤ p.cost :=
  interval_cost p hv 1 (by decide) h

/-- A six-direction cut or two disjoint five-direction windows suffice. -/
theorem matmul_4x4_lower_bound_of_windows (p : Program) (hv : ValidMatmul4x4 p)
    {deficit : Nat} (h : CheapScan.OperandWindows 4 []
      (List.zip p.inputs (symbolicInputs 4)) 0 p.ops deficit) (hd : 2 ≤ deficit) :
    448 ≤ p.cost :=
  matmul_4x4_lower_bound_of_returns p hv (hd.trans h.le_returns)

end Matmul4x4.LowerBound""")
p.write_text(s)
