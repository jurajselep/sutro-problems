import Matmul4x4.Proofs.MajorLeafCatalogue

namespace Matmul4x4.Proofs.FastCensus
open MajorLeafTables MajorLeafCatalogue
abbrev F := Fin 16
set_option maxRecDepth 20000
set_option maxHeartbeats 200000000

/-- The finite statement includes the annihilator multiplicity bound for an
arbitrary tag and the two weighted cut maxima in the full-span case. -/
def census (m : Major) : Bool :=
  if m.q0.val%2 != 0 || size m > 4 then true else
  let ts := tags m
  let an := orthogonal ts
  let a := pop an
  let h := size m
  let values := match h with
    | 0 | 1 => a == 15
    | 2 => a == 7 || a == 15
    | 3 => a == 1 || a == 7 || a == 15
    | _ => a == 0 || a == 1 || a == 3 || a == 7
  values && (if a == 0 then
    let cut := weighted ts
    h == 4 && pop ts == 5 && pop cut == 10 &&
    points.all (fun t => !(ts.testBit t.val) || pop (cut &&& seen t) ≤ 4) &&
    points.all (fun t => points.all (fun u => pop (cut &&& (seen t ||| seen u)) ≤ 9))
  else points.all (fun t => 2*pop (an &&& seen t) ≤ a+1))

private theorem test_page : ∀ (b c d : F), census ⟨0,b,c,d⟩ = true := by decide +kernel
end Matmul4x4.Proofs.FastCensus
