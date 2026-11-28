"""Replay archived exclusions and independently reconstruct the 163 structural rows."""
import gzip
import json
from pathlib import Path
import sys
from time import perf_counter

root = Path(__file__).resolve().parents[2]
def locate(n):
    return next(root.glob(f'attempt_{n:04d}_*/work'))
def load(path):
    return json.loads(path.read_text())
def records(path):
    return [json.loads(line) for line in path.read_text().splitlines()]
def key(case):
    return (*case[:-1], tuple(case[-1]))

start = perf_counter()
sys.path.insert(0, str(locate(639)))
from encode import inventory, model
sys.path.insert(0, str(locate(615)))
from verify import check

low = records(locate(624) / 'low-45.jsonl')
extra = [load(p) for p in locate(624).glob('result-*.json')]
case_checks = []
for r in low:
    case = r['case']
    values = inventory(case)
    if 'tag' in r:
        assert sum(case[4] >> f & 1 for f in range(16)) == 2
        assert str(values[r['tag'] - 1]) == r['value']
        outcome = {'method': 'odd spectrum', 'fractional_inventory': r['value']}
    else:
        matches = [p for p in [r, *extra] if p['case'] == case and p.get('proof') and not p.get('symmetry')]
        if matches:
            rows, box, _ = model(case, values)
            leaves, splits = check([(lo, hi, list(terms.items())) for lo, hi, terms in rows], box, matches[0]['proof'])
            outcome = {'method': 'exact integer tree', 'separators': leaves, 'splits': splits}
        else:
            assert case == [36,51,0,1738,0,0,30,21,[]]
            outcome = {'method': '163-row LRAT', 'replay': 'work/replay.log'}
    case_checks.append({'case': case, **outcome})
assert len(case_checks) == 8

with gzip.open(locate(615) / 'integer-models.jsonl.gz', 'rt') as inp:
    models = {key(r['case']): r for r in map(json.loads, inp)}
checked = set()
for path in locate(615).glob('proofs-*.jsonl'):
    for r in records(path):
        k = key(r['case'])
        assert k not in checked
        m = models[k]
        check(m['rows'], m['bounds'], r['proof'])
        checked.add(k)
assert checked == models.keys()
branch_elapsed = perf_counter() - start

native = locate(601)
live = {key(r) for r in records(native / 'live.jsonl')}
cut = {key(r[0]) for r in records(native / 'certs.jsonl')}
inventory_cut = {key(r) for r in records(locate(606) / 'branch-eliminated.jsonl')}
near_cut = {key(r['case'] if isinstance(r, dict) else r[0]) for r in records(locate(609) / 'near-certs.jsonl')}
closed = {k for k in live if k[:3] == (40,40,0)}
low_keys = {key(r['case']) for r in low}
parts = [inventory_cut,near_cut,closed,low_keys,checked]
assert len(cut) == 10926 and len(live) == 818 and not cut & live
assert len(closed) == 1
assert sum(map(len,parts)) == len(set.union(*parts))
assert set.union(*parts) == live
frontier = load(locate(613) / 'new-frontier449.json')
covered_aggregate = { (p,c,d,sum(k-2 for k in more),0,h.bit_count(),n.bit_count())
    for p,d,c,h,n,_,_,_,more in cut | live }
missing_aggregate = {tuple(r) for r in frontier['profiles']} - covered_aggregate

out = {
    'low_product_profiles': case_checks,
    'archived_degree_mask_cases':len(cut | live),
    'archived_degree_mask_partition':dict(local=len(cut), inventory=len(inventory_cut), near=len(near_cut),
                                         closed=len(closed), low=len(low_keys), branched=len(checked)),
    'archive_intersection_with_613':len(frontier['profiles'])-len(missing_aggregate),
    'attempt_613_aggregate_profile_count':len(frontier['profiles']),
    'aggregate_profiles_without_a_601_degree_mask_case':sorted(missing_aggregate),
    'low_and_branch_independently_rechecked_models':7+len(checked),
    'low_and_branch_replay_seconds_including_imports':branch_elapsed,
    'elapsed_seconds':perf_counter()-start,
}
Path(__file__).with_name('coverage.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out))
