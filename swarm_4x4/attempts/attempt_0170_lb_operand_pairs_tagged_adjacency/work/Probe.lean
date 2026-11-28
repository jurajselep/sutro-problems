import Matmul4x4.Proofs.SharedImageLeaf
import Matmul4x4.Proofs.ExactProducts
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.Pigeonhole
#synth DecidableEq LinVec
#synth BEq LinVec
#synth LawfulBEq LinVec
#check Fin.succ_inj
#check Bool.beq_eq_decide_eq
#check List.Nodup.idxOf_getElem
#check List.reduceReplicate
#check Matmul4x4.Spec.Correct
#check Matmul4x4.Spec.stepProgram
#check Matmul4x4.Spec.runProgram
#check Matmul4x4.Proofs.FourUse.collectEssMulWedgesExact
#check Matmul4x4.Proofs.Algebra.collectEssMulWedgesExact
