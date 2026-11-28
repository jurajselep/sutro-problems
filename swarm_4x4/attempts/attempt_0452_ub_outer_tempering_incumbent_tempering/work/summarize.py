"""Count distinct arithmetic orders across graphs and retain a deepest witness."""
from pathlib import Path
import sys

from audit import decode, records

out = Path('work')
seen = set()
deepest = (-1, None, None)
for name in sys.argv[1:]:
    archive = out / f'{name}.irs'
    by_id = {}
    for hdr, ir in records(archive):
        if hdr[0] == 'EXIT':
            continue
        i, score, parent, depth, left, width = map(int, hdr)
        by_id[i] = hdr, ir
        seen.add(decode(ir)[2])
        if depth > deepest[0]:
            path = []
            cursor = i
            while cursor:
                step, _ = by_id[cursor]
                path.append(step)
                cursor = int(step[2])
            deepest = depth, name, i
            (out / 'deep-tie.ir').write_text(ir)
            (out / 'deep-tie.path').write_text(
                f'{name}\n' + ''.join(' '.join(x) + '\n' for x in reversed(path)))
    print(name, len(by_id), 'combined distinct', len(seen))
print('deepest', deepest)
