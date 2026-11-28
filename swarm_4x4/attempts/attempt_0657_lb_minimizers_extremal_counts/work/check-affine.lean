import Matmul4x4.Proofs.AffineCertificate
open Matmul4x4.Proofs.AffineCertificate

-- The constraints x ≤ 0 and x ≥ 1 have an exact integer refutation.
example : (Tree.close [(0,1),(1,1)]).check [(0,[-1]), (-1,[1])] [] = true := rfl

-- Changing the lower bound to zero leaves a feasible boundary value.
example : (Tree.close [(0,1),(1,1)]).check [(0,[-1]), (0,[1])] [] = false := rfl

-- A witness needs both bounds, as well as membership in the allowed profiles.
example : (Tree.witness [(0,0)]).check [(0,[1])] [[(0,0)]] = false := rfl
example : (Tree.witness [(0,0)]).check [(0,[-1]), (0,[1])] [] = false := rfl

#print axioms Tree.soundWith
