import Matmul4x4.LowerBound
#print axioms Matmul4x4.Proofs.ReentryEscrow.zero_charge_iff_no_bad_cut
#print axioms Matmul4x4.Proofs.ReentryEscrow.physical_bad_cut_payment

open Matmul4x4.Proofs.ReentryEscrow
def lose : Event := ⟨false, false, false⟩
def restore : Event := ⟨true, false, true⟩
def readCheap : Event := ⟨true, true, false⟩
def readSlow : Event := ⟨false, true, true⟩
#guard badCut true true [lose, restore, readCheap]
#guard restoreWrites .resident [lose, restore, readCheap] == 1
#guard slowCharges .resident [lose, restore, readCheap] == 0
#guard slowCharges .resident [lose, readSlow, readSlow] == 1
#guard !badCut true true [readCheap, lose]
