"""Move pure character-mask definitions before the graph-specific semantic lemmas."""
from pathlib import Path
p=Path(__file__).resolve().parent.parent/'candidate/lean/Matmul4x4/Proofs'
s=(p/'MajorLeafTables.lean').read_text()
m=(p/'MajorLeafCatalogue.lean').read_text()
def section(body,a,b):
    return body[body.index(a):body.index(b,body.index(a))]
tables=section(s,'abbrev F','theorem cell_spec')+section(s,'def seen (','theorem seen_spec')+section(s,'def pop4','end Matmul4x4.')
catalogue=section(m,'abbrev F','private theorem has_point')+section(m,'private def word','private theorem word_bit')+section(m,'private def hasMatch','theorem eligible_iff')+section(m,'def points :','theorem points_eq_finList')+section(m,'def orthogonal','theorem weighted_spec')
(p/'MajorLeafMaskData.lean').write_text('namespace Matmul4x4.Proofs.MajorLeafTables\n'+tables+'end Matmul4x4.Proofs.MajorLeafTables\n\nnamespace Matmul4x4.Proofs.MajorLeafCatalogue\nopen MajorLeafTables\n'+catalogue.replace('private def word','def word').replace('private def hasMatch','def hasMatch')+'end Matmul4x4.Proofs.MajorLeafCatalogue\n')
s=section(s,'import ','abbrev F')+section(s,'theorem cell_spec','def seen (')+section(s,'theorem seen_spec','def pop4')+'end Matmul4x4.Proofs.MajorLeafTables\n'
(p/'MajorLeafTables.lean').write_text('import Matmul4x4.Proofs.MajorLeafMaskData\n'+s)
for a,b in [('abbrev F','private theorem has_point'),('private def word','private theorem word_bit'),('private def hasMatch','theorem eligible_iff'),('def points :','theorem points_eq_finList'),('def orthogonal','theorem weighted_spec')]:
    m=m.replace(section(m,a,b),'')
m=m.replace('private theorem has_point','set_option maxRecDepth 8192\nset_option maxHeartbeats 100000000\n\nprivate theorem has_point')
(p/'MajorLeafCatalogue.lean').write_text(m)
d=p/'MajorLeafCensusDefinition.lean';d.write_text(d.read_text().replace('import Matmul4x4.Proofs.MajorLeafCatalogue','import Matmul4x4.Proofs.MajorLeafMaskData'))
