from pathlib import Path
w=Path(__file__).resolve().parent
d=w.parent/'candidate/lean/Matmul4x4/Proofs'
src=next(w.parents[1].glob('attempt_0582*/candidate/lean/Matmul4x4/Proofs'))
sound=(src/'FourMaskSound.lean').read_text()
definitions=sound[sound.index('abbrev F'):sound.index('private theorem vtable')]
weight=sound[sound.index('def weight'):sound.index('private theorem sum_vertices')]
pairs=sound[sound.index('def leafOK'):sound.index('theorem leaf_ok')]
prefix='namespace Matmul4x4.Proofs.FourMaskSound\n'
(d/'FourMaskWords.lean').write_text(prefix+definitions.replace('(l : Label)','(l : F × F)').replace(': Vertex →',': List (F × F) →')+weight+pairs+'end Matmul4x4.Proofs.FourMaskSound\n')
(d/'FourMaskSound.lean').write_text('import Matmul4x4.Proofs.FourMaskWords\n'+sound.replace(definitions,'').replace(weight,'').replace(pairs,''))
check=(src/'FourMaskCheck.lean').read_text()
c=check.index('structure Cert');e=check.index('theorem sound')
defs=check[c:e];g=defs[defs.index('private theorem getF'):defs.index('def dark')]
(d/'FourMaskCalculations.lean').write_text('import Matmul4x4.Proofs.Pigeonhole\nimport Matmul4x4.Proofs.FourMaskWords\nnamespace Matmul4x4.Proofs.FourMaskCheck\nopen Pigeonhole FourMaskSound\n'+defs.replace(g,'')+'end Matmul4x4.Proofs.FourMaskCheck\n')
(d/'FourMaskCheck.lean').write_text('import Matmul4x4.Proofs.FourMaskCalculations\n'+check[:c]+g+check[e:])
for i,s in enumerate(sorted(src.glob('FourMaskPage*.lean'))):
    dep='FourMaskCalculations' if i<3 else f'FourMaskPage{i-3:02}'
    (d/s.name).write_text(s.read_text().replace('Proofs.FourMaskCheck\nnamespace','Proofs.'+dep+'\nnamespace',1).replace('import Matmul4x4.Proofs.FourMaskCheck\n','import Matmul4x4.Proofs.'+dep+'\n',1))
for s in d.glob('FourMaskIndex*.lean'):s.unlink()
data=(src/'FourMaskData.lean').read_text()
a=data.index('def rankPart')
data=data[:a]+'''/-- Colexicographic position of four strictly increasing nonzero selectors. -/
def atFour (i j k l : F) := choose (coeff i 1 + coeff j 2 + coeff k 3 + coeff l 4)
'''+data[data.index('def key',a):]
(d/'FourMaskData.lean').write_text(data)
index='''import Matmul4x4.Proofs.FourMaskData
namespace Matmul4x4.Proofs.FourMaskData
open FourMaskSound
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem registered : ∀ (i : F), 0<i → ∀ (j : F), i<j → ∀ (k : F), j<k → ∀ (l : F), k<l →
    (atFour i j k l).exc=key i j k l := by decide +kernel
end Matmul4x4.Proofs.FourMaskData
'''
(d/'FourMaskIndex.lean').write_text(index)
out=(src/'FourMaskOutcome.lean').read_text()
out='import Matmul4x4.Proofs.FourMaskIndex\nimport Matmul4x4.Proofs.FourMaskCheck\n'+out[out.index('namespace Matmul4x4.Proofs.FourMaskOutcome'):]
out=out[:out.index('private theorem registered')]+out[out.index('private theorem key_bit'):]
out=out.replace('  obtain ⟨i,j,k,l,eq⟩ := as_four es (by simpa [es] using four)\n','')
out=out.replace('  have recEq := registered i j k l (eq ▸ nz) (eq ▸ nd)','''  let ordered := es.mergeSort (fun f g => decide (f≤g))
  have perm : ordered.Perm es := List.mergeSort_perm _ _
  obtain ⟨i,j,k,l,eq⟩ := as_four ordered (perm.length_eq.trans (by simpa [es] using four))
  have sort := List.pairwise_mergeSort (le:=fun f g : F => decide (f≤g))
    (by intro a b c ha hb; simp_all; omega) (by intro a b; simp; omega) es
  change ordered.Pairwise _ at sort
  have distinct := perm.nodup_iff.mpr nd
  have nz' : (0:F)∉ordered := fun h => nz (perm.mem_iff.mp h)
  rw [eq] at sort distinct nz'
  simp only [List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,
    List.pairwise_nil,decide_eq_true_eq] at sort
  simp at distinct nz'
  have recEq := registered i (by omega) j (by omega) k (by omega) l (by omega)''').replace('key_bit,←eq] at h','key_bit,←eq,perm.mem_iff] at h')
(d/'FourMaskOutcome.lean').write_text(out)
