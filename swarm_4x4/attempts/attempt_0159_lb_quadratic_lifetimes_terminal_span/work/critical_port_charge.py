"""Separate reads charging the last full-rank cut from later births."""
import json
from pathlib import Path
import sys

from trace_ports import build, insert, rank_mod
from exact_cut_support import profile


def test(path, tier):
    _, states, args, kinds, dsts, quad, ends, linear = build(path, with_linear=True)
    suffix = {}
    for head in reversed(args):
        for v, _ in args[head]:
            if not quad[v]:
                insert(suffix, linear[v])
        if len(suffix) == 32:
            break
    else:
        raise AssertionError('No full-rank pure suffix')
    cut = head - 1
    packed = {v: quad[v] << 32 | linear[v] for v in quad}
    suffix_products = [packed[v] for v, op in kinds.items() if v > cut and op == 'mul']
    width = rank_mod(suffix_products, list(suffix.values()) + [packed[v] for v in ends])
    assert width >= 35
    prefix = sum(a > tier for j, operands in args.items() if j <= cut for _, a in operands)
    reads = sum(a > tier for operands in args.values() for _, a in operands)
    reads += sum(dsts[v] > tier for v in ends)
    cert = Path(__file__).parent / f'{path.stem}-tier{tier}-duals.json'
    profile(path, tier, certificate=cert)
    later = [row['producer'] for row in json.loads(cert.read_text()) if row['producer'] > cut]
    floor = max(0, width - tier) + prefix + len(later)
    assert floor <= reads
    print(f'{path.name} tier={tier} cut={cut} width={width} prefix={prefix} '
          f'new={later} disjoint_floor={floor} actual={reads}')


if __name__ == '__main__':
    for path in map(Path, sys.argv[1:]):
        for tier in (16, 25):
            test(path, tier)
