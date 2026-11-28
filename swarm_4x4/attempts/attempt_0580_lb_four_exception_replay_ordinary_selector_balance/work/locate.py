from pathlib import Path
w=Path(__file__).resolve().parent
proof=w.parent/'candidate/lean/Matmul4x4/Proofs'
names=[]
for i in range(16):
    name=f'FourMaskIndex{i:02}';names.append(name)
    (proof/f'{name}.lean').write_text(f'''import Matmul4x4.Proofs.FourMaskData
namespace Matmul4x4.Proofs.FourMaskData
open FourMaskSound FourMaskCheck
set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
theorem index{i} : ∀ (j k l : F), 0∉[({i}:F),j,k,l] → [({i}:F),j,k,l].Nodup →
    (atFour {i} j k l).exc=key {i} j k l := by decide +kernel
end Matmul4x4.Proofs.FourMaskData
''')
(w/'indices').write_text('\n'.join(names)+'\n')
preamble=''.join('import Matmul4x4.Proofs.'+n+'\n' for n in names)
s=preamble+'''namespace Matmul4x4.Proofs.FourMaskOutcome
open Pigeonhole PhysicalEndpointCensus FourMaskCheck FourMaskData FourMaskSound
private theorem registered (i j k l : F) (nonzero : 0∉[i,j,k,l]) (nd : [i,j,k,l].Nodup) :
    (atFour i j k l).exc=key i j k l := by
  have options : ∀ t : F, '''+' ∨ '.join(f't={i}' for i in range(16))+''' := by decide
  rcases options i with '''+'|'.join('e' for i in range(16))+''' <;> subst i
'''+''.join(f'  · exact index{i} j k l nonzero nd\n' for i in range(16))
(proof/'FourMaskOutcome.lean').write_text(s)
