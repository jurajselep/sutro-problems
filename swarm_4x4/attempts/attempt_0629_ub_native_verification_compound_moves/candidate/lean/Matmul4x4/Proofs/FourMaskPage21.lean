import Matmul4x4.Proofs.FourMaskPage18
namespace Matmul4x4.Proofs.FourMaskData
open FourMaskSound FourMaskCheck
def page21 : Array Cert := #[
⟨53256,4,[],[]⟩,
⟨53264,3,[],[]⟩,
⟨53280,3,[],[]⟩,
⟨53312,7,[],[]⟩,
⟨53376,3,[],[]⟩,
⟨53504,4,[],[]⟩,
⟨53760,7,[],[]⟩,
⟨54272,3,[],[]⟩,
⟨55296,7,[],[]⟩,
⟨57346,2,[],[]⟩,
⟨57348,1,[],[]⟩,
⟨57352,2,[],[]⟩,
⟨57360,1,[],[]⟩,
⟨57376,4,[],[]⟩,
⟨57408,2,[],[]⟩,
⟨57472,3,[],[]⟩,
⟨57600,3,[],[]⟩,
⟨57856,1,[],[]⟩,
⟨58368,3,[],[]⟩,
⟨59392,1,[],[]⟩,
⟨61440,3,[],[]⟩]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ok21 : page21.toList.all check=true := by decide +kernel
end Matmul4x4.Proofs.FourMaskData
