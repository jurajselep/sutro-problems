import Matmul4x4.Proofs.PhysicalMajorCuts
import Matmul4x4.Proofs.MajorLeafCuts
import Matmul4x4.Proofs.LeafEndpointProfile

namespace Matmul4x4.Proofs.TwoMajorEndpointCut
open Pigeonhole Algebra CharacterRows CharacterIntersection TaggedAdjacency
open MajorLeafCuts (two_cut)
open EndpointStarBudget (swap)
open PhysicalMajorCuts (cutChars cut_size cut_hits actualMajor actual_zero actual_size actual_eligible)
set_option maxRecDepth 10000

private abbrev F := Fin 16
#check Matmul4x4.Proofs.MajorLeafCuts.two_cut
