from pathlib import Path
root=Path('candidate/lean/Matmul4x4/Proofs')
src=(root/'ConnectedLeafBudget.lean').read_text()
start=src.index('omit [DecidableEq V] in\nprivate theorem Reach.join')
end=src.index('/-- In a binary adjacency',start)
helpers=src[start:end].replace('private theorem Reach.join','private theorem reachJoin').replace('private theorem Reach.flip','private theorem reachFlip').replace('(Reach.here.step e.symm).join ih','reachJoin (Reach.here.step e.symm) ih')
body=src[src.index('  classical\n  let vs := ambient.filter',end):src.index('end Matmul4x4')]
body=body.replace('(reach a ((vertex a).mp ha).2).flip.join (reach b ((vertex b).mp hb).2)', 'reachJoin (reachFlip (reach a ((vertex a).mp ha).2)) (reach b ((vertex b).mp hb).2)')
body=body.replace('    obtain ⟨ha,h1,hb⟩ := hf v hv\n    have hm := (vertex v).mpr ⟨ha,root_reaches_support es neighbors hedge root z hroot hz huniq v hb⟩','    obtain ⟨ha,hr,h1⟩ := hf v hv\n    have hm := (vertex v).mpr ⟨ha,hr⟩').replace('hd v ((vertex v).mp hv).1','hd v ((vertex v).mp hv).1 ((vertex v).mp hv).2')
matrix=(root/'MatrixLeafBudget.lean').read_text()
parity=matrix[matrix.index('private theorem parity_filter'):matrix.index('/-- A 33-vertex')]
(root/'DistinctNearLeaves.lean').write_text('''import Matmul4x4.Proofs.TwoMajorEndpointCut
import Matmul4x4.Proofs.PhysicalFrontierCuts

namespace Matmul4x4.Proofs.DistinctNearLeaves
open Pigeonhole Algebra CharacterRows CharacterIntersection TaggedAdjacency
open EndpointStarBudget GlobalEndpointBudget InverseLeaf SharedImageLeaf
open PhysicalCharacterBudget ConnectedLeafBudget
section
variable {V : Type} [DecidableEq V]

'''+helpers+'''private theorem rooted_budget (ambient : List V) (es : List (V × V))
    (nd : ambient.Nodup) (ends : ∀ e ∈ es, e.1 ∈ ambient ∧ e.2 ∈ ambient)
    (root : V) (failed : List V) (nf : failed.Nodup)
    (hf : ∀ v ∈ failed, v ∈ ambient ∧ Reach es root v ∧ degree es v = 1)
    (physical : V → Nat) (hd : ∀ v ∈ ambient, Reach es root v → degree es v ≤ physical v) :
    failed.length ≤ 2+sumList (fun v => physical v-2) ambient := by
'''+body+'''end

'''+parity)
