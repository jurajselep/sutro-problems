import Matmul4x4.Proofs.QuadraticReserve
import Matmul4x4.Proofs.FirstSpill
import Matmul4x4.Proofs.CleanBasis
import Matmul4x4.Proofs.OperandMixing
import Matmul4x4.Proofs.ResidentCut
import Matmul4x4.Locked.Spec
import Matmul4x4.Proofs.LoomisWhitney
import Matmul4x4.Proofs.CreationCluster
import Matmul4x4.Proofs.CutwidthM1
import Matmul4x4.Proofs.CheapForms

namespace Matmul4x4.LowerBound

open Matmul4x4.Spec
open Matmul4x4.Proofs
open Matmul4x4.Proofs.Pigeonhole
open Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra
open Matmul4x4.Proofs.SpaceTime
open Matmul4x4.Proofs.FourUse

set_option maxHeartbeats 8000000 in
theorem saturation_at_438 (c n₀ n₁ n₄ m₄ q₄ t₀ prod q₁ e₄ r₉ d distinct : Nat)
    (hc₀ : 32 ≤ c + n₀) (hc₁ : 31 ≤ c + n₁) (hc₄ : 28 ≤ c + n₄)
    (ht : n₀ + 2*prod + 64 ≤ t₀)
    (hproduct : n₀ + 3*prod + 32 ≤ t₀) (hcheap : 536 + 5*c ≤ 2*t₀ + 2*m₄ + 4*prod)
    (hq₁ : prod + 32 ≤ 2 * q₁)
    (hcharge : 538 + 5*c ≤ 2*t₀ + 2*m₄ + 4*prod ∨ 408 + 5*c ≤ 2*n₀ + 2*m₄ + 8*prod)
    (hpaired : 528 + 5*c ≤ 4*(n₁ + m₄ + q₁) + 6*prod)
    (hcut3 : 93 ≤ 3*n₄ + m₄ + 3*q₄)
    (he : 12 ≤ e₄) (hspill : 13 ≤ e₄+q₄)
    (hoverlap : q₄ ≤ 2 → 96 ≤ 3*n₄+m₄+2*q₄)
    (hmix : 196 ≤ t₀ + m₄) (hr₉ : 34 ≤ r₉)
    (hcopy₄ : 656+3*c ≤ 2*t₀+2*n₀+4*m₄+4*prod)
    (hcopy₉ : 756 ≤ 2*t₀+2*n₀+4*r₉+c+4*prod)
    (hcharge₉ : 588 + 3*c ≤ 2*t₀ + 2*r₉ + 4*prod ∨
      522 + 3*c ≤ 2*t₀ + 2*r₉ + 2*prod)
    (hreserve₀ : n₀ + 3*prod + 32 + d ≤ t₀)
    (hreserve₁ : prod + 32 + 2*d ≤ 2*q₁)
    (hdual : 960 + 10*c ≤ 4*(n₀+m₄+36) + 16*prod + 8*d)
    (hpair₉ : 564 + c ≤ 4*(r₉+n₁+d)+8*prod)
    (hinc : 120 ≤ distinct + 2*prod)
    (h4 : 2*distinct ≤ n₀+m₄+36+2*d)
    (h9 : distinct+21 ≤ r₉+c+n₁+d)
    (hcap : t₀+n₁+prod+q₁+n₄+m₄+q₄+e₄+r₉ ≤ 379) :

    c = 0 ∧ 36 ≤ prod ∧ prod ≤ 38 ∧ distinct + 2*prod = 120 := by
  have hread : 1800 + 13*c ≤ 8*(t₀ + prod) + 6*m₄ := by omega
  by_cases hq : q₄ ≤ 2
  · have ho := hoverlap hq
    rcases hcharge with h | h <;> rcases hcharge₉ with h9 | h9 <;> grind
  · rcases hcharge with h | h <;> rcases hcharge₉ with h9 | h9 <;> grind
#print axioms saturation_at_438
end Matmul4x4.LowerBound
