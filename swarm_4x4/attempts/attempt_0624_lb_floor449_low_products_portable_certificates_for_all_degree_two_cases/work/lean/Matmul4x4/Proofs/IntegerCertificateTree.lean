import Matmul4x4.Proofs.EndpointLinearReplay

namespace Matmul4x4.Proofs.IntegerCertificateTree
open EndpointLinearReplay

/-- Branching on an integer coordinate covers the parent domain exactly. -/
inductive Tree where
  | leaf (rows : List Weighted) (boxes : List Box)
  | split (coordinate : Nat) (atMost : Int) (left right : Tree)

def Verified : Tree → Prop
  | .leaf rows boxes => total boxes (ceiling rows) < target rows
  | .split _ _ l r => Verified l ∧ Verified r

def Admits (x : Nat → Int) : Tree → Prop
  | .leaf rows boxes =>
    (∀ b∈boxes,b.lo≤x b.key ∧ x b.key≤b.hi) ∧
    (∀ r∈rows,r.row.lower ≤ total boxes (fun b => r.row.coeff b.key*x b.key))
  | .split j k l r => (x j≤k → Admits x l) ∧ (k+1≤x j → Admits x r)

theorem impossible (t : Tree) (verified : Verified t) (x : Nat → Int) (fit : Admits x t) : False := by
  induction t with
  | leaf rows boxes => exact exclude rows boxes verified x fit.1 fit.2
  | split j k l r il ir =>
    by_cases less : x j≤k
    · exact il verified.1 (fit.1 less)
    · exact ir verified.2 (fit.2 (by omega))

#print axioms impossible
end Matmul4x4.Proofs.IntegerCertificateTree
