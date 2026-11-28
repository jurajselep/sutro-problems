import json
from pathlib import Path
import sys
from paired import solve

data = json.loads(Path(sys.argv[1]).read_text())
fullness = '--full' in sys.argv
for zero in (True, False):
    result = solve(data, zero, float(sys.argv[2]), fullness)
    if result:
        Path(f'work/witness-{Path(sys.argv[1]).stem}-{int(zero)}-{int(fullness)}.json').write_text(
            json.dumps(result)+'\n')
