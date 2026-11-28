"""Attribute a physical schedule's cost above the fixed-DAG dual bound."""
from collections import Counter, defaultdict
import json
from pathlib import Path
import sys

from pinned_fork import parse

control, *_ = parse('work/control.ir')
price_data = json.loads(Path('work/prices.json').read_text())
scale = price_data['cost_scale']
serial = {r.root: i for i, r in reversed(list(enumerate(control)))}
budgets = {root: price_data['budgets'][str(i)] for root, i in serial.items()}

for path in sys.argv[1:]:
    replicas, *_ = parse(path)
    charges = Counter()
    rents = Counter()
    unused = 0
    by_cut = defaultdict(list)
    for cut, tier, price in price_data['prices']:
        time = 16 * ((cut + 1) // 2) - (cut % 2)
        live = [r for r in replicas if r.tier == tier and r.birth <= time < max(r.reads)]
        for r in live:
            rents[r.root] += price
        vacancy = 2 * tier - 1 - len(live)
        assert vacancy >= 0
        unused += price * vacancy
        if vacancy:
            by_cut[cut].append((tier, vacancy, price))
    for r in replicas:
        charges[r.root] += r.tier * len(r.reads)
    excess = {root: scale * charges[root] + rents[root] - budgets[root] for root in serial}
    assert min(excess.values()) >= 0
    assert sum(excess.values()) + unused == (sum(charges.values()) - 665) * scale
    print(path, 'scale', scale, 'root excess',
          {key: value for key, value in excess.items() if value}, 'unused rent', unused,
          'vacancies', dict(by_cut))
