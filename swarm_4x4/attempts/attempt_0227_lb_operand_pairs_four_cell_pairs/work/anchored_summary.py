from collections import Counter
from pathlib import Path
import json

root=Path(__file__).resolve().parent
rows = {}
for line in (root/'frontier448.txt').read_text().splitlines():
    head, body = line.split('|')
    idx, distinct, slack4, slack9, *_ = map(int,head.split())
    row = tuple(map(int,body.split()))
    rows[idx] = distinct, slack4, slack9, row
status=Counter()
for idx,(distinct,b4,b9,row) in rows.items():
    # If one original remains untouched in high memory, its four exact
    # operands for the rank-four slice consume three redundant Hall entries.
    # This is the old high-supply obstruction; it entails no cheap loss.
    n4=row[3]
    if n4 < 28 and b4 < 3:
        case='untouched-high collision'
    elif (root/f'anchor-{idx}.json').exists():
        source=json.loads((root/f'anchor-{idx}.json').read_text())
        case='solution with real ADD/COPY' if all(op[0] != 'cancel' for op in source['ops']) else 'solution with abstract cancellations'
    else:
        case='open'
    status[case]+=1
    print(idx, distinct, (b4,b9),case)
print(status)
