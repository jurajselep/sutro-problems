import Matmul4x4.Proofs.CutwidthM1
#check List.filter_eq_self
#check List.filter_eq_self.mpr
#check List.filter_const
example (xs : List Nat) : xs.filter (fun _ => true) = xs := by simp
