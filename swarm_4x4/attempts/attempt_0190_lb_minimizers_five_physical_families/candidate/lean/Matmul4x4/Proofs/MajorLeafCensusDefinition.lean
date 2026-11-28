import Matmul4x4.Proofs.MajorLeafCatalogue

namespace Matmul4x4.Proofs.MajorLeafCensus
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

theorem all16 (p : F → Prop) (h0 : p 0) (h1 : p 1) (h2 : p 2) (h3 : p 3) (h4 : p 4) (h5 : p 5) (h6 : p 6) (h7 : p 7) (h8 : p 8) (h9 : p 9) (h10 : p 10) (h11 : p 11) (h12 : p 12) (h13 : p 13) (h14 : p 14) (h15 : p 15) : ∀ x, p x := by
  have vals : ∀ x : F, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 ∨ x = 15 := by decide
  intro x
  rcases vals x with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> subst x <;> assumption

end Matmul4x4.Proofs.MajorLeafCensus
