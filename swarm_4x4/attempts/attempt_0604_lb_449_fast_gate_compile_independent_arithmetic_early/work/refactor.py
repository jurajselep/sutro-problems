from pathlib import Path
w=Path(__file__).resolve().parent
d=w.parent/'candidate/lean/Matmul4x4/Proofs'
src=next(w.parents[1].glob('attempt_0602*/candidate/lean/Matmul4x4/Proofs'))
# Keep the research lemmas available, while the locked gate checks just the
# two published lower-bound declarations and their transitive dependencies.
f=(src.parent/'LowerBound.lean').read_text()
score=f[f.index('def bestLBScore'):f.index('\n',f.index('def bestLBScore'))]
a=f.index('/-- Every valid program exceeds')
b=f.index('/-- The high-read budget',a)
(d.parent/'LowerBound.lean').write_text('import Matmul4x4.Proofs.FiveOccupancyParity\n\nnamespace Matmul4x4.LowerBound\nopen Matmul4x4.Spec Matmul4x4.Proofs\n\n'+score+'\n\n'+f[a:b]+'end Matmul4x4.LowerBound\n')
(d/'PreviousFloorConsequences.lean').write_text('import Matmul4x4.LowerBound\n'+(f[:a]+f[b:]).replace(score+'\n',''))
# The family definitions contain only integer arithmetic.
ty=(src/'Cap448FamilyTypes.lean').read_text()
(d/'Cap448FamilyTypes.lean').write_text(ty.replace('import Matmul4x4.Proofs.TwoFinalCuts\n',''))
f=(src/'Cap448FamilyCounts.lean').read_text()
(d/'Cap448FamilyCounts.lean').write_text('import Matmul4x4.Proofs.TwoFinalCuts\n'+f)
# Keep the expensive purely finite profile enumeration independent of the physical lemmas.
s=(src/'Cap448Profiles.lean').read_text()
a=s.index('private def capacity');b=s.index('private theorem project');c=s.index('abbrev Profile');e=s.index('theorem classify')
defs=(s[a:b]+s[c:e]).replace('private def capacity','def capacity').replace('private def necessary','def necessary').replace('private theorem sweep','theorem sweep').replace('private theorem recover','theorem recover').replace('private def test','def test')
(d/'Cap448ProfileTable.lean').write_text('import Matmul4x4.Proofs.Pigeonhole\nnamespace Matmul4x4.Proofs.Cap448Profiles\n'+defs+'end Matmul4x4.Proofs.Cap448Profiles\n')
(d/'Cap448Profiles.lean').write_text('import Matmul4x4.Proofs.Cap448ProfileTable\n'+s[:a]+s[b:c]+'open Pigeonhole\n'+s[e:])
# The 256-bit compatibility table is numerical. Bridge each individual
# small mask to the physical inverse character with only two 16x16 checks.
(d/'MajorLeafCellCheck.lean').write_text('''import Matmul4x4.Proofs.MajorLeafMaskData
import Matmul4x4.Proofs.FourMaskWords
namespace Matmul4x4.Proofs.MajorLeafTables
def wordFailure (t l f : F) :=
  (FourMaskSound.vmask t).testBit f.val && !(FourMaskSound.dmask l).testBit f.val
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cell_word : ∀ (k : Nibble) (b t l : F),
    (cell k b).testBit (16*t.val+l.val) = decide (∀ j : Nibble,
      wordFailure t l (point k j) = true → b.val.testBit j.val = true) := by decide +kernel
end Matmul4x4.Proofs.MajorLeafTables
''')
s=(src/'MajorLeafTables.lean').read_text().replace('import Matmul4x4.Proofs.MajorLeafMaskData','import Matmul4x4.Proofs.MajorLeafCellCheck')
s=s.replace('theorem cell_spec', '''private theorem vtable : ∀ t f : F, (FourMaskSound.vmask t).testBit f.val = charBit f t := by decide
private theorem dtable : ∀ l f : F, (FourMaskSound.dmask l).testBit f.val = charBit l (inverseCode f) := by decide

theorem cell_spec''')
s=s.replace('b.val.testBit j.val = true) := by decide','''b.val.testBit j.val = true) := by
  intro k b t l
  rw [cell_word, decide_eq_decide]
  simp only [wordFailure, vtable, dtable, failed]''')
(d/'MajorLeafTables.lean').write_text(s)
# Stagger the highest-memory integer proofs. The completed products are
# consumed together by Cap448FamilyCounts, after the physical two-cut proof.
for case,prev in [('11','01'),('21','30'),('31','11')]:
    name=f'Cap448FamilyCase{case}.lean'
    (d/name).write_text((src/name).read_text().replace('import Matmul4x4.Proofs.Cap448FamilyTypes',f'import Matmul4x4.Proofs.Cap448FamilyCase{prev}'))
