"""Select diverse archived 665 controls by capture geometry and read-cost profile."""
from collections import Counter
from pathlib import Path
import random
import sys

from audit import records
from matmul import matmul as mm

root = Path(__file__).resolve().parent
rng = random.Random(265)
for label, filename in enumerate(sys.argv[1:]):
    seen = set()
    selection = []
    for cost, _, kind, ir in records(Path(filename)):
        if cost != 665:
            continue
        _, ops, _ = mm._parse(ir)
        copy_layout = tuple((i, args[0], args[1]) for i,(op,args) in enumerate(ops) if op == "copy")
        profile = tuple(sorted(Counter((op, args[-1]) for op,args in ops).items()))
        key = (copy_layout, profile)
        if key not in seen:
            seen.add(key)
            selection.append(ir)
    rng.shuffle(selection)
    for i, ir in enumerate(selection[:12]):
        (root / f"seed_{label}_{i:02d}.ir").write_text(ir)
    print(filename, len(selection), min(12,len(selection)), flush=True)
