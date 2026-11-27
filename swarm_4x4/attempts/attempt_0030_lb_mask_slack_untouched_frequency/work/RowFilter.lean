import Matmul4x4.Proofs.FreshForms

namespace Matmul4x4.Proofs.FreshForms

open Matmul4x4.Spec Matmul4x4.Proofs.Pigeonhole Matmul4x4.Proofs.TierDecomp
open Matmul4x4.Proofs.Algebra Matmul4x4.Proofs.SpaceTime Matmul4x4.Proofs.FourUse
open Classical

example (a : Fin 16) : CharacterRows.charBit 0 a = false := by rfl

example (rows : List CharacterRows.Row) (e : LinVec) :
    (rows.filter (fun r => decide (r.u = e ∨ r.v = e))).length =
      ((rows.map (fun r => (r.u, r.v))).filter (fun w => decide (w.1 = e ∨ w.2 = e))).length := by
  rw [List.filter_map, List.length_map]
  rfl

end Matmul4x4.Proofs.FreshForms
