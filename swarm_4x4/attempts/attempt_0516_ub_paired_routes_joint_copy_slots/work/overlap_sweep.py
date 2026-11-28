"""Find new pairs of genuine arithmetic consumers sharing overlapping replicas."""
from concurrent.futures import ThreadPoolExecutor
from collections import defaultdict
from itertools import combinations

from ir_tools import parse
from sweep import trial


def main():
    ev, labels, _, _ = parse('work/control.ir')
    uses = defaultdict(list)
    for tick, (op, _, operands) in ev.items():
        if op in ('copy', 'exit'):
            continue
        for j in operands:
            uses[labels[j]].append(tick//16)
    configs = []
    for root in range(32):
        for first, later in combinations(uses[root], 2):
            lo, hi = max(0, first-8), min(112, first+4)
            touches = {labels[src] for tick, (_, _, operands) in ev.items()
                       if lo <= tick//16 <= hi for src in operands}
            roots = sorted({root} | touches.intersection(range(32)))
            release = [labels[i] for tick, (op, i, _) in ev.items()
                       if lo <= tick//16 <= hi and op not in ('copy', 'exit')]
            configs.append((f'overlap_{root}_{first}_{later}', [
                '--roots', *roots, '--window', lo, hi,
                '--overlap', root, first, later, '--release', *release,
                '--seconds', 6,
            ]))
    with ThreadPoolExecutor(max_workers=3) as pool:
        tasks = [pool.submit(trial, n, opts) for n, opts in configs]
        for task in tasks:
            task.result()


if __name__ == '__main__':
    main()
