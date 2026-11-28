import Matmul4x4.Proofs.CutWindows
import Matmul4x4.LowerBound

#print axioms Matmul4x4.Proofs.CutWindows.certified_window_reads
#print axioms Matmul4x4.Proofs.CutWindows.detected_address_live
#print axioms Matmul4x4.Proofs.CutWindows.overwritten_ports_charge
#print axioms Matmul4x4.Proofs.CutWindows.fresh_version_read_adds_to_width
#print axioms Matmul4x4.Proofs.RankLossResult.fresh_rank_loss_tradeoff
#print axioms Matmul4x4.LowerBound.matmul_4x4_lower_bound
#reduce Matmul4x4.LowerBound.bestLBScore
