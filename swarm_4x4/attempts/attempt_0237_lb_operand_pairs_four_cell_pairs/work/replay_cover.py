"""Export optional-event support to the native exact-cover search."""
import json
from pathlib import Path
from subprocess import run
import sys

from relabel import score, support
from slice_hall import stage_events

root = Path(__file__).resolve().parent
for path in sorted(Path(sys.argv[1]).glob('anchor-*.json')):
    for mode in ('same-tier', 'retimed'):
        events = stage_events(json.loads(path.read_text()), mode)
        masks = support(events)
        matrix = '\n'.join(' '.join(map(str, row)) for row in masks)
        result = run([root / 'cover'], input=matrix, text=True, check=True,
                     capture_output=True, timeout=21).stdout.splitlines()
        print(path.stem, mode, result[0], flush=True)
        if result[0].startswith('feasible'):
            blocks = [tuple(map(int, line.split())) for line in result[1:]]
            assert sorted(v for block in blocks for v in block) == list(range(32))
            assert all(score([masks[i][j] for i in block[:4] for j in block[4:]],
                             len(events)) == 16 for block in blocks)
            print(blocks, flush=True)
