from pathlib import Path
proof = Path('candidate/lean/Matmul4x4/Proofs')
src = (proof/'CheapScan.lean').read_text()
helpers = src.split('/-- If the scan')[0].split('private def Pure')[0].split('/--')[0]
helpers = helpers.replace('import Matmul4x4.Proofs.FreshForms', 'import Matmul4x4.Proofs.CleanBasis')
helpers = helpers.replace('namespace Matmul4x4.Proofs.CheapScan', 'namespace Matmul4x4.Proofs.OperandHall')
helpers += 'open Matmul4x4.Proofs.CopyCharge\n\n'
helpers += src[src.index('private theorem qadd_zero'):src.index('private theorem vadd_zero')]
helpers += src[src.index('private theorem read_pair_zero'):src.index('private theorem scan')]
helpers += src[src.index('private theorem pairPayment'):src.index('private theorem combinedScan')]
ref = (proof/'CopyCharge.lean').read_text()
scan = ref[ref.index('private theorem pair_scan'):ref.index('/-- Both sources')]
scan = scan.replace('pair_scan','scan')
scan = scan.replace('cc.length ≤ cheap.length + traceMulQZero S m ops +\n          traceNonMulQZero 1 m ops + cancellationReads m ops', '''2 * cc.length + traceAddSubQZero m ops ≤
          2 * (cheap.length + traceMulQZero S m ops +
            traceNonMulQZero 0 m ops + cancellationReads m ops)''')
scan = scan.replace('by simp [traceMulQZero, traceNonMulQZero, cancellationReads]','by simp [traceMulQZero, traceNonMulQZero, cancellationReads, traceAddSubQZero]')
scan = scan.replace('traceNonMulQZero, cancellationReads,','traceNonMulQZero, cancellationReads, traceAddSubQZero, isAddSub,')
scan = scan.replace('readPredCount isQZero 1 m (instSrcs (.copy d s))','readPredCount isQZero 0 m (instSrcs (.copy d s))').replace('show 1 < s by omega','hpos')
scan = scan.replace("isMulInst, hs0, hm1", "isMulInst, Bool.false_eq_true, ite_false, hs0, hm1")
scan = scan[:scan.index('      | add d s t | sub d s t =>')] + Path('work/final_tail.lean').read_text()
(proof/'OperandHall.lean').write_text(helpers + scan)
