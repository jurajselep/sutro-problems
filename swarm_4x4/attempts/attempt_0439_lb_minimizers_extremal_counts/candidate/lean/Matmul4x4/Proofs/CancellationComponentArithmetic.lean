import Init

namespace Matmul4x4.Proofs.CancellationComponentArithmetic

/-- The four or six demands per retained component are pooled into the physical
operand slots. The separate input-frequency bound removes the clean counter. -/
theorem eliminateClean (p d supply clean : Nat)
    (frequency : 480 + 5*clean ≤ 4*d + 8*p)
    (component : 6*(32+d) ≤ 6*supply + 2*clean + 2*p) :
    1920 + 22*d ≤ 30*supply + 26*p := by omega

/-- A merged component either survives as a nonsingleton or is among the
unmerged coordinates. Touched final singletons and merges spend disjoint
reservations. The component slot certificate needs only the retained classes. -/
theorem poolLedger (p d supply clean merged touched singletons classes : Nat)
    (partition : classes + merged + touched = 32)
    (reservations : d + merged + touched ≤ supply)
    (untouched : singletons ≤ clean)
    (slots : 6*classes ≤ 2*p + 2*singletons) :
    6*(32+d) ≤ 6*supply + 2*clean + 2*p := by omega

/-- Product count, minimum distinct count, and four-cell supply from the
two archived projections, deduplicated after forgetting other counters. -/
def archiveCases : List (Nat × Nat × Nat) := [
  (35, 52, 69), (35, 52, 70), (36, 50, 66), (36, 50, 67), (36, 50, 68),
  (36, 51, 67), (36, 51, 68), (36, 51, 69), (36, 52, 67), (36, 52, 68),
  (36, 52, 69), (36, 52, 70), (37, 48, 64), (37, 48, 65), (37, 49, 65),
  (37, 49, 66), (37, 50, 65), (37, 50, 66), (37, 51, 66), (38, 46, 61),
  (38, 46, 62), (38, 47, 63), (38, 48, 63), (38, 48, 64), (38, 49, 64),
  (39, 43, 59), (39, 44, 60), (40, 43, 58), (40, 43, 59)
]

private theorem archiveCheck :
    archiveCases.all (fun r => 30*r.2.2 + 26*r.1 < 1920 + 22*r.2.1) = true := by
  decide

/-- Every archived case contradicts the linear component budget. -/
theorem archiveImpossible (p minimum supply distinct : Nat)
    (row : (p, minimum, supply) ∈ archiveCases)
    (bound : minimum ≤ distinct)
    (budget : 1920 + 22*distinct ≤ 30*supply + 26*p) : False := by
  have result := of_decide_eq_true (List.all_eq_true.mp archiveCheck _ row)
  dsimp at result
  omega

end Matmul4x4.Proofs.CancellationComponentArithmetic
