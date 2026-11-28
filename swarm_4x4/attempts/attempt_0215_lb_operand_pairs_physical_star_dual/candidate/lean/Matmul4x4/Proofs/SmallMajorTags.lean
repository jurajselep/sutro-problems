import Matmul4x4.Proofs.SmallMajorPage0
import Matmul4x4.Proofs.SmallMajorPage2
import Matmul4x4.Proofs.SmallMajorPage4
import Matmul4x4.Proofs.SmallMajorPage6
import Matmul4x4.Proofs.SmallMajorPage8
import Matmul4x4.Proofs.SmallMajorPage10
import Matmul4x4.Proofs.SmallMajorPage12
import Matmul4x4.Proofs.SmallMajorPage14
namespace Matmul4x4.Proofs.SmallMajorTags
open MajorLeafTables MajorLeafCatalogue
set_option maxRecDepth 20000
set_option maxHeartbeats 30000000
open Pigeonhole
private theorem all_checked (m : Major) : check m=true :=
  (MajorLeafCensus.all16 (fun a => ∀ b c d : F,check ⟨a,b,c,d⟩=true)
   page0 page1 page2 page3 page4 page5 page6 page7 page8 page9 page10 page11 page12 page13 page14 page15) m.q0 m.q1 m.q2 m.q3
variable [DecidableEq Algebra.LinVec]
theorem length_bound (rs : List CharacterRows.Row) (ks : List Algebra.LinVec)
    (h : (AllLeafFailures.high rs ks).length≤6) :
    (AllLeafFailures.compatibleTags (AllLeafFailures.high rs ks)).length≤
      population (AllLeafFailures.high rs ks).length := by
  let m := PhysicalMajorCuts.actualMajor rs ks
  have a := all_checked m
  have z : has m 0=false := PhysicalMajorCuts.actual_zero rs ks
  have sz : size m=(AllLeafFailures.high rs ks).length := PhysicalMajorCuts.actual_size rs ks
  simp [check,z,sz,Nat.not_lt.mpr h] at a
  have lists : AllLeafFailures.compatibleTags (AllLeafFailures.high rs ks) =
      points.filter (fun t => (tags m).testBit t.val) := by
    rw [points_eq_finList]
    unfold AllLeafFailures.compatibleTags
    apply List.filter_congr
    intro t _
    apply Bool.eq_iff_iff.mpr
    rw [PhysicalMajorCuts.actual_eligible]
    simp [AllLeafFailures.compatibleTags,mem_finList]
  have p := MajorLeafWeights.pop_spec (tags m)
  have cv : ∀ b : Bool, b.toNat=b2n b := by decide
  simp only [cv,GlobalEndpointBudget.count_indicator] at p
  rw [lists,←p]
  exact a
end Matmul4x4.Proofs.SmallMajorTags
