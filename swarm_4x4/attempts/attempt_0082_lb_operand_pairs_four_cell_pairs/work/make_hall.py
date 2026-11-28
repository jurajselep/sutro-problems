from pathlib import Path
base = Path('candidate/lean/Matmul4x4/Proofs')
src = (base/'CheapScan.lean').read_text()
part = src.split('private def Pure')[0].split('/--')[0]
part = part.replace('import Matmul4x4.Proofs.FreshForms','import Matmul4x4.Proofs.CleanBasis').replace('namespace Matmul4x4.Proofs.CheapScan','namespace Matmul4x4.Proofs.OperandHall')
text = part + Path('work/hall_body.lean').read_text()
(base/'OperandHall.lean').write_text(text)
