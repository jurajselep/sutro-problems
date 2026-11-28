import Matmul4x4.Proofs.MajorLeafPage0
import Matmul4x4.Proofs.MajorLeafPage2
import Matmul4x4.Proofs.MajorLeafPage4
import Matmul4x4.Proofs.MajorLeafPage6
import Matmul4x4.Proofs.MajorLeafPage8
import Matmul4x4.Proofs.MajorLeafPage10
import Matmul4x4.Proofs.MajorLeafPage12
import Matmul4x4.Proofs.MajorLeafPage14

namespace Matmul4x4.Proofs.MajorLeafCensus
open MajorLeafCatalogue
theorem checked (m : Major) : census m = true := (all16 (fun a => ∀ b c d : F, census ⟨a,b,c,d⟩=true) page0 page1 page2 page3 page4 page5 page6 page7 page8 page9 page10 page11 page12 page13 page14 page15) m.q0 m.q1 m.q2 m.q3

end Matmul4x4.Proofs.MajorLeafCensus
