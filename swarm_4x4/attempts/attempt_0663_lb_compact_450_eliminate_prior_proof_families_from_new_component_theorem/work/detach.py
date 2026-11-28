"""Detach the new component arithmetic from the unused historical case census."""
from pathlib import Path
import sys
tree=Path(sys.argv[1])/'Matmul4x4/Proofs'
imports=[s for s in (tree/'Cap448FamilyProgram.lean').read_text().splitlines() if s.startswith('import ') and not s.endswith('Cap448FamilyCounts')]
p=tree/'Floor449Tiers.lean'
p.write_text(p.read_text().replace('import Matmul4x4.Proofs.Cap448FamilyProgram','\n'.join(imports)))
for name in ('Floor449Census','Component449','Component450'):
    file=tree/(name+'.lean')
    if file.is_file():file.write_text(file.read_text().replace(' Cap448FamilyProgram',''))
