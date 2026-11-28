import Matmul4x4.Proofs.Pigeonhole
import Matmul4x4.Proofs.FourMaskWords
namespace Matmul4x4.Proofs.FourMaskCheck
open Pigeonhole FourMaskSound
structure Cert where
  exc : Nat
  probe : F
  pos : List F
  neg : List F
deriving Inhabited

def low (c : Cert) := 65534 ^^^ c.exc
def allF (g : F → Bool) := (finList 16).all g
def dark (c : Cert) := allF fun t => !(vmask t).testBit c.probe.val ||
  allF fun h => !(leafOK (low c) t h)
def leafBound (c : Cert) := allF fun t => t==0 ||
  decide (weight (vmask t) c.neg + 1 ≤ weight (vmask t) c.pos) ||
  allF fun h => !(leafOK (low c) t h)
def pairs (c : Cert) := allF fun t => allF fun u =>
  let v := vmask t ||| vmask u
  decide (weight v c.neg ≤ weight v c.pos) ||
  allF fun h => allF fun k => !(pairOK (low c) t h u k)
def check (c : Cert) : Bool :=
  decide (low c < 65536) && (if c.probe≠0 then dark c else
    ((c.pos.length==c.neg.length) && (c.pos++c.neg).all (fun f => (low c).testBit f.val) &&
      leafBound c && pairs c))

end Matmul4x4.Proofs.FourMaskCheck
