"""Assemble the final report from the completed CP-SAT logs."""
import re
from pathlib import Path

logs = Path('work/logs')
runs = {p.stem: p.read_text() for p in sorted(logs.glob('*.log')) if not p.stem.startswith('verify-')}
proofs = [name for name, log in runs.items() if 'status: INFEASIBLE' in log]
open_ = [(name, re.search(r'best_bound: (\d+)', log).group(1)) for name, log in runs.items()
         if 'status: UNKNOWN' in log]
active = [name for name, log in runs.items() if 'CpSolverResponse summary:' not in log]
score = min(int(match) for log in runs.values() for match in re.findall(r'canonical=(\d+)', log))
assert score == 665

lines = [
    'RESULT       Best canonical score 665, tying the frozen incumbent. candidate/best_4x4.ir is byte-identical to the frozen snapshot.',
    'CHANGE       work/window.py jointly chooses operation order, equivalent-replica edges and exact physical coloring in the 402-unit suffix [69,137), using zero-based instruction indices. It fixes the full live-in values and addresses and the sixteen output values. The fixed-boundary probes also pin output addresses.',
    '             Attempt 339 swept tier-one owners. This formulation conditions on the full set of values in the four cheapest cells on both sides of the A13 capture. It permits up to fifteen reduction trees on selected outputs, optional relay changes and pooled capacity by tier when exit addresses can move. Exit reads are charged individually.',
    'CHECKS       Fixed-order, pooled-exit, full-tree, optional-copy, frontier and split-charge positive controls proved 665 in their respective domains. A composite tie made from five disjoint operation swaps also scored 665. The locked independent evaluator and cached-Spec Lean theorem passed both the control and composite tie. Each Lean check reported only propext, Classical.choice and Quot.sound.',
    f'DID NOT WORK At cap 664, {len(proofs)} branches proved INFEASIBLE.',
]
for first in range(0, len(proofs), 6):
    lines.append('             ' + ', '.join(proofs[first:first+6]) + '.')
lines.append(f'             {len(open_)} branches returned UNKNOWN. Complete-program lower bounds follow.')
for first in range(0, len(open_), 5):
    lines.append('             ' + ', '.join(f'{name}={bound}' for name, bound in open_[first:first+5]) + '.')
if active:
    lines.append('             No final solver status was available for ' + ', '.join(active) + '.')
lines += [
    '             The first two commands targeted an optional copy still read by the frozen suffix. The reruns either extended the window to cover all those reads or made that copy mandatory.',
    'RISKS        Exact results apply to the enumerated branches, including their operation-position, routing, frontier and tier restrictions. The unrestricted window remains unresolved. Commands and logs are indexed in work/REPRODUCE.txt.',
    'NEXT LEVER   Enumerate and join two independently optimized suffix halves keyed by exact tier and outstanding consumer sets for the values live across the A13 capture.',
]
assert len(lines) <= 40
Path('work/REPORT.md').write_text('\n'.join(lines) + '\n')
