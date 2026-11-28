"""Enumerate distinct non-incumbent boundary-tier states within four changes."""
import json
import subprocess
import sys
from pathlib import Path

from score import score_4x4

flex = [part for v in (101, 105, 112, 116, 120, 124) for part in ('--flex', str(v))]
states = Path('work/states.json')
if '--resume' not in sys.argv:
    states.write_text('[]')
limit = 40 if '--resume' in sys.argv else 12
for index in range(len(json.loads(states.read_text())), limit):
    signature = Path(f'work/seam-state-{index}.json')
    ir = Path(f'work/seam-state-{index}.ir')
    result = subprocess.run([sys.executable, '-B', 'work/window.py', '96', '127',
                             *flex, '--balance', '--seam', 'active', '--radius', '1',
                             '--cap', '665', '--changes', '4', '--different-seam', '1',
                             '--band', '7', '--cliques', '--workers', '1', '--seconds', '8',
                             '--output', str(ir), '--exclude-signatures', str(states),
                             '--signature-out', str(signature)],
                            capture_output=True, text=True, check=True)
    print(index, result.stdout.strip(), flush=True)
    if not signature.exists():
        break
    occupied = json.loads(states.read_text())
    prefix = json.loads(signature.read_text())
    assert prefix not in occupied
    occupied.append(prefix)
    states.write_text(json.dumps(occupied))
    if score_4x4(ir.read_text()) < 665:
        break
