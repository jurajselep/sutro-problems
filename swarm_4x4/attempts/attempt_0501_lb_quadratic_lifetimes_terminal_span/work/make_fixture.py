"""Embed the four strict controls for direct kernel replay."""
from pathlib import Path

WORK = Path(__file__).resolve().parent
sections = ["""import Matmul4x4.Proofs.LifetimeCorridor
open Matmul4x4.Spec Matmul4x4.Proofs.CutwidthM1
open Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.LifetimeCorridor
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
"""]
for branch, score, double_score in [("retention",697,696),("recomputation",699,698)]:
    for double in (False,True):
        file = f"rotation_{branch}_" + ("double_cheap" if double else "high")
        inputs, *ops, outputs = (WORK / (file + ".ir")).read_text().splitlines()
        early, late = 6, 8 if double else 7

        def encode(seq):
            return "[" + ",\n  ".join("." + op + " " + args.replace(",", " ")
                for op,args in (line.split() for line in seq)) + "]"

        sections.append(f"""namespace {file}
def pre : List Inst := {encode(ops[:early])}
def mid : List Inst := {encode(ops[early:late])}
def tail : List Inst := {encode(ops[late:])}
def prog : Program := ⟨[{inputs}], pre ++ (mid ++ tail), [{outputs}]⟩
private def initial : Mem := List.zip prog.inputs (symbolicInputs 4)
private def atEarly : Mem × Nat := (runOps initial 0 pre).getD ([],0)
private def atLate : Mem × Nat := (runOps atEarly.1 atEarly.2 mid).getD ([],0)
private def result : Mem × Nat := (runOps atLate.1 atLate.2 tail).getD ([],0)
private theorem hm : runOps atEarly.1 atEarly.2 mid = some atLate := by rfl
private theorem ht : runOps atLate.1 atLate.2 tail = some result := by rfl
private theorem hout : ∀ a ∈ prog.outputs, a ≥ 1 := by
  intro a ha
  simp only [prog, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with {' | '.join(['rfl']*16)} <;> decide

example : scoreMatmul 4 prog = some {double_score if double else score} := by decide
private theorem lateWidth : (liveTau tail prog.outputs).length = 35 := by decide
""")
        if double:
            sections.append("""theorem replay : 21 ≤ opsReadsAbove 16 prog + exitReadsAbove 16 prog := by
  have h := reserve_and_window prog pre mid tail 16 rfl ht hout
  have hc : countGt 16 (allSrcs mid) = 2 := by decide
  simpa only [lateWidth, hc] using h
""")
        else:
            head, raw = ops[early].split()
            dest, *src = raw.split(",")
            charge = (f"left\n    exact ⟨{src[0]}, by decide, by decide⟩" if branch=="retention" else
                      f"right\n    exact ⟨{dest}, by decide, by decide, by decide⟩")
            sections.append(f"""theorem replay : 11 ≤ opsReadsAbove 25 prog + exitReadsAbove 25 prog := by
  apply lifetime_charge prog pre mid tail 25 10 rfl hm ht hout
  · decide
  · rw [lateWidth]; decide
  · {charge}
""")
        sections.append(f"end {file}\n#print axioms {file}.replay\n")
(WORK / "Fixture.lean").write_text("\n".join(sections))
