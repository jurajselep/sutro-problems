"""Choose alternate equal-score seeds by arithmetic-order distance."""
import gzip
import json
from pathlib import Path
import random
import sys
from bridge import Parent, verify_and_score_ir

root = Path(__file__).resolve().parents[3]
archive = Path(sys.argv[1] if len(sys.argv) > 1 else 'work/plateau.jsonl.gz')
randomizer = random.Random(328)
incumbent = Parent(Path('candidate/best_4x4.ir').read_text())
pool = []
for p in sorted((root / 'attempts').glob('attempt_0265*/work/*.ir')):
    if p.name.startswith(('seed_', 'switch_')):
        pool.append(p.read_text())
with gzip.open(archive, 'rt') as f:
    pool.extend(json.loads(line)['ir'] for line in f)
unique = {}
for ir in pool:
    p = Parent(ir)
    if p.order != incumbent.order:
        unique.setdefault(p.order, ir)
randomizer.shuffle(pool := list(unique))
chosen = [incumbent.order]
for i in range(12):
    order = max(pool, key=lambda c:min(sum(x!=y for x,y in zip(c,o,strict=True)) for o in chosen))
    pool.remove(order)
    print(i, min(sum(x!=y for x,y in zip(order,o,strict=True)) for o in chosen), flush=True)
    chosen.append(order)
    ir = unique[order]
    assert verify_and_score_ir(ir) == 665
    Path(f'work/alt328_{i:02}.ir').write_text(ir)
