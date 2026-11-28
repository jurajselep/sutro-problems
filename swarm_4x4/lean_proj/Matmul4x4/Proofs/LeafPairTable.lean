import Matmul4x4.Proofs.InversePairingCharacter
namespace Matmul4x4.Proofs.LeafPairTable
open Pigeonhole Algebra InversePairingCharacter
set_option maxRecDepth 10000

private def tags : Array Nat := #[
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,11,0,9,0,7,0,0,13,
  0,0,0,6,0,0,0,2,0,0,0,15,0,10,0,0,
  0,0,6,0,0,0,0,10,0,0,0,2,0,1,0,0,
  0,0,0,0,0,14,12,0,0,5,0,0,0,0,4,0,
  0,0,0,0,14,0,4,0,0,12,0,0,0,0,3,0,
  0,0,0,0,12,4,0,0,0,3,0,0,0,0,5,0,
  0,0,2,10,0,0,0,0,0,0,0,1,0,15,0,0,
  0,11,0,0,0,0,0,0,0,0,13,0,9,0,0,8,
  0,0,0,0,5,12,3,0,0,0,0,0,0,0,14,0,
  0,9,0,0,0,0,0,0,13,0,0,0,8,0,0,7,
  0,0,15,2,0,0,0,1,0,0,0,0,0,6,0,0,
  0,7,0,0,0,0,0,0,9,0,8,0,0,0,0,11,
  0,0,10,1,0,0,0,15,0,0,0,6,0,0,0,0,
  0,0,0,0,4,3,5,0,0,14,0,0,0,0,0,0,
  0,13,0,0,0,0,0,0,8,0,7,0,11,0,0,0]

def tagOf (a b : F) : F := Fin.ofNat 16 (tags[16*a.val+b.val]?.getD 0)

def failures (t l : F) : List F := (finList 16).filter (failed t l)

private def checks (t l : F) : Bool :=
  match failures t l with
  | [a,b] => tagOf a b == t && tagOf b a == t
  | _ => true

private theorem checked : (finList 16).all (fun t => (finList 16).all (checks t))=true := by decide

theorem tag_of_failures (t l a b : F) (eq : failures t l=[a,b]) :
    tagOf a b=t ∧ tagOf b a=t := by
  have one := forall_fin_of_all _ (forall_fin_of_all _ checked t) l
  simpa [checks,eq] using one

#print axioms tag_of_failures
end Matmul4x4.Proofs.LeafPairTable
