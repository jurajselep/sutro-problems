"""Check exact route dependency, read partition, and integer fixed-trace lower bound."""
import argparse
from collections import Counter
from pathlib import Path

from triple import Screen, SCALE, describe, ea, input_routes, np


def signature(program):
    roots, _, _ = input_routes(program)
    rename = {r:r for r in range(32)}
    arithmetic = []
    for op in program.ops:
        if op.code == 'copy':
            continue
        arithmetic.append((op.code, tuple(rename[roots.get(v,v)] for v in op.srcs)))
        rename[op.dest] = 31 + len(arithmetic)
    return arithmetic, tuple(rename[v] for v in program.outputs)


def read_cost(program, addresses):
    costs = Counter()
    for op in program.ops:
        costs[op.code] += sum(ea.addr_cost(addresses[v]) for v in op.srcs)
    costs['exit'] = sum(ea.addr_cost(addresses[v]) for v in program.outputs)
    return costs


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--candidate', type=Path, default=Path('candidate/best_4x4.ir'))
    parser.add_argument('--roots', type=int, nargs='+', default=(30,29))
    args = parser.parse_args()
    source, baseline = ea.parse_ir_to_ssa(Path('work/control.ir').read_text())
    ir = args.candidate.read_text()
    program, addr = ea.parse_ir_to_ssa(ir)
    assert signature(program) == signature(source)
    assert len(set(addr[v] for v in range(32))) == 32
    assert len(set(addr[v] for v in program.outputs)) == 16
    for program_, addr_ in [(source,baseline),(program,addr)]:
        print('read costs',dict(read_cost(program_,addr_)))
    _, copies, uses = input_routes(program)
    for root in args.roots:
        chain = copies[root]
        assert len(chain)==2
        first, second = (program.ops[k] for k in chain)
        assert first.srcs == (root,) and second.srcs == (first.dest,)
        path, tiers, partition, between = describe(program,addr,root)
        assert len(set(tiers)) == 3 and partition[2:] == (2,2) and 1 in partition
        print('root',root,'copy instruction indices',chain,'product indices',
              [i for i,_ in uses[root]],'addresses',path,'tiers',tiers,
              'partition',partition,'arithmetic gaps between copies',between)
    expected = ea.verify_and_score_ir(ir)
    assert sum(read_cost(program,addr).values()) == expected
    certified = False
    screen = Screen(program, 8)
    for pref in screen.prefixes:
        price = np.diff(pref, axis=0)
        assert int(price.min())>=0
        # The tier-eight zero-price bound also lower-bounds any larger tier.
        if np.any(price[:,-1]):
            continue
        interval_charge = pref[screen.e] - pref[screen.b]
        reads = SCALE * screen.r[:,None] * screen.tier
        raw = int((interval_charge + reads).min(axis=1).sum() - (price * (2*screen.tier-1)).sum())
        lower = (raw+SCALE-1)//SCALE
        print('integer replay lower bound',lower,'from',raw,'/',SCALE)
        certified |= lower == expected
    assert certified, 'could not certify exactness with these rational prices'


if __name__ == '__main__':
    main()
