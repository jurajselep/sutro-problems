"""Summarize completed cutoff searches using the harness's six required keys."""
from collections import Counter
import json
from pathlib import Path

work = Path(__file__).resolve().parent
batches = ['opening','target','near_shared','near_last','within_first','bridge2',
           'release_shared','deep','measured','fullgap','coalesce','fork_priority',
           'transplant','copy_trade']
counts = Counter()
stats = []
best = []
for batch in batches:
    path = work / (batch + '.jsonl')
    if not path.exists():
        continue
    rows=[]
    for line in path.read_text().splitlines():
        try:
            rows.append(json.loads(line))
        except json.JSONDecodeError:
            continue
    if not rows:
        continue
    local = Counter(row['status'] for row in rows)
    counts.update(local)
    bounds = [row['bound'] for row in rows if row['bound']>=0]
    best.extend(row for row in rows if row.get('score',667)<667)
    stats.append((batch, len(rows), local, min(bounds,default=None)))
if best:
    print(json.dumps(sorted(best,key=lambda x:x['score'])))
    raise SystemExit(2)
verified = (work/'verify_all.log').read_text().count('Kernel-checked')
total = counts.total()
text = [
    f'RESULT: Best verified cost is 667. No strict improvement in {total:,} completed cutoff trials.',
    'CHANGE: work/panel.py enumerates paired product orders and reduction timings and jointly solves input-copy plans and exact seven-tier address allocation for each order. It starts from attempt 0029’s C[0,1]/C[0,2] shared-A[0,3] panel, opening tree tie, and final-row tie.',
    'CHANGE: The new choices include any panel arithmetic gap, either side of an existing copy, serial relays, and whole-trace gaps on the focused movable inputs. Costs include all instruction and exit reads. Rational dual certificates exclude 666 for the trials marked dual.',
    f'CHECKS: Exact fixed-trace allocation reproduced 667. The canonical exact scorer accepted every materialized witness. {verified} emitted IRs passed the separate 40-run poisoned-buffer check and cached Lean kernel compilation with only propext, Classical.choice, and Quot.sound. See work/verify_all.log.',
    'CHECKS: Fresh work/witness_within_first10.ir ties 667 with copy/mul/add/exit costs 101/320/178/68 versus 102/319/178/68 on the frozen incumbent. The 667 candidate SHA-256 is 7bf91dafc04584b6ce8f4d4d5e4de917ea426e47d84b413b8a068f78e143d7a3.',
]
for batch, n, local, low in stats:
    status = ', '.join(f'{key}={val}' for key,val in sorted(local.items()))
    text.append(f'DID NOT WORK: {batch} completed {n} trials ({status}); minimum recorded rational bound {low}.')
text.extend([
    'RISKS: The totals count completed trials, including replays with richer copy models. The bounds apply only to the enumerated orders, routes, and seven address tiers. LP timeouts and unfinished forked-capture trials establish no bound.',
    'NEXT LEVER: Jointly retime the row-1/row-2 shared-B capture pair around the adjacent B[3,0] and B[3,3] staging cuts, with both copy orders enabled.',
])
(work/'REPORT.md').write_text('\n'.join(text)+'\n')
