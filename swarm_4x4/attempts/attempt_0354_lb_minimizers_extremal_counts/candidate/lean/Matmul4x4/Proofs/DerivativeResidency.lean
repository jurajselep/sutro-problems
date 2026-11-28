import Matmul4x4.Proofs.NestedResidency
import Matmul4x4.Proofs.OneTouchDerivative

namespace Matmul4x4.Proofs.DerivativeResidency

open Matmul4x4.Spec Matmul4x4.Proofs.Algebra
open Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.NestedResidency
open Matmul4x4.Proofs.OneTouchDerivative

/-- Charge the joint residency budget for original versions whose high one-touch
case would generate the live partners with fewer than four vectors. The caller
supplies the original-coordinate and generator correspondence for its trace. -/
theorem weighted_reads_of_short_high_generators
    (p : Program) (hv : ValidMatmul4x4 p) (vs : List Version) (ps : List Price)
    (assign : Version → Band) (original : Version → Option (Fin 32))
    (gs : Version → List LinVec) (slope : Nat)
    (hc : ∀ price ∈ ps, spentOnCut vs assign price ≤ capacity price * price.amount)
    (hspan : ∀ v ∈ vs, assign v = .high → v.weight = 1 →
      ∀ u, original v = some u → ∀ x ∈ partners p u, InSpan linXorMod (gs v) x) :
    let required := fun v => (original v).isSome && decide (v.weight = 1 ∧ (gs v).length < 4)
    (1 + slope) * (vs.map Version.weight).sum +
        (vs.map fun v => if required v then requiredPenalty ps slope v else 0).sum ≤
      read16 vs assign + slope * read25 vs assign +
        capacityPrice ps + (vs.map (slack ps slope)).sum := by
  dsimp only
  apply weighted_reads_with_required vs ps assign _ slope hc
  intro v hmem hrequired hband
  cases hu : original v with
  | none => simp [hu] at hrequired
  | some u =>
      have hs : v.weight = 1 ∧ (gs v).length < 4 := by
        simpa [hu] using hrequired
      exact (Nat.not_lt_of_ge (generators_ge_four p hv u (gs v)
        (hspan v hmem hband hs.1 u hu))) hs.2

private def markRead (addr phase : Nat) :
    List (Nat × Version) → List (Nat × Version)
  | [] => []
  | (home, v) :: rest =>
    if addr = home then (home, { v with last := phase, weight := v.weight + 1 }) :: rest
    else (home, v) :: markRead addr phase rest

/-- Address and SSA version, ordered by birth. Sources use the latest version
before a write, and each occurrence is counted including exit reads. -/
def physicalVersions (p : Program) : List (Nat × Version) := Id.run do
  let mut versions := (p.inputs.zipIdx.map fun (addr, i) => (addr, ⟨i, 0, 0, 0⟩)).reverse
  let mut phase := 0
  for inst in p.ops do
    phase := phase + 2
    let (dest, sources) := match inst with
      | .copy d a => (d, [a])
      | .mul d a b | .add d a b | .sub d a b => (d, [a, b])
    for source in sources do
      versions := markRead source (phase - 1) versions
    versions := (dest, ⟨p.inputs.length + phase / 2 - 1, phase, phase, 0⟩) :: versions
  for addr in p.outputs do
    versions := markRead addr (phase + 1) versions
  return versions.reverse

def originalCoordinate (v : Version) : Option (Fin 32) :=
  if h : v.birth = 0 ∧ v.id < 32 then some ⟨v.id, h.2⟩ else none

def bandAt (p : Program) (v : Version) : Band :=
  match (physicalVersions p).find? (fun av => av.2.id == v.id) with
  | none => .high
  | some (addr, _) => if addr ≤ 16 then .low else if addr ≤ 25 then .middle else .high

/-- Apply the joined estimate to the two projections of the given program.
Capacity and short-generator bounds can now be discharged against one trace. -/
theorem physical_weighted_reads (p : Program) (hv : ValidMatmul4x4 p)
    (ps : List Price) (gs : Version → List LinVec) (slope : Nat)
    (hc : ∀ price ∈ ps, spentOnCut ((physicalVersions p).map Prod.snd) (bandAt p) price ≤
      capacity price * price.amount)
    (hspan : ∀ v ∈ (physicalVersions p).map Prod.snd, bandAt p v = .high → v.weight = 1 →
      ∀ u, originalCoordinate v = some u →
        ∀ x ∈ partners p u, InSpan linXorMod (gs v) x) :
    let vs := (physicalVersions p).map Prod.snd
    let required := fun v =>
      (originalCoordinate v).isSome && decide (v.weight = 1 ∧ (gs v).length < 4)
    (1 + slope) * (vs.map Version.weight).sum +
        (vs.map fun v => if required v then requiredPenalty ps slope v else 0).sum ≤
      read16 vs (bandAt p) + slope * read25 vs (bandAt p) +
        capacityPrice ps + (vs.map (slack ps slope)).sum :=
  weighted_reads_of_short_high_generators p hv _ ps _ _ gs slope hc hspan

end Matmul4x4.Proofs.DerivativeResidency
