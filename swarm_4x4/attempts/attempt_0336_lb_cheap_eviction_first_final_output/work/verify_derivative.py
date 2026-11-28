"""Independent replay using multilinear degree-2 monomials instead of gate tags."""
from itertools import product
import json

from one_touch import ROOT, rank, read_ir, replay


def direct_derivatives(inputs, exits, events):
    linear = {address: {j} for j, address in enumerate(inputs)}
    quadratic = {address: set() for address in inputs}
    for op, dst, sources, *_ in events:
        a = sources[0]
        if op == 'copy':
            l, q = linear[a], quadratic[a]
        else:
            b = sources[1]
            if op == 'mul':
                l, q = set(), set()
                for u, v in product(linear[a], linear[b]):
                    if u != v:
                        pair = (min(u, v), max(u, v))
                        q.symmetric_difference_update((pair,))
            else:
                l = linear[a] ^ linear[b]
                q = quadratic[a] ^ quadratic[b]
        linear[dst], quadratic[dst] = l, q
    contractions = {}
    for u, addr in enumerate(inputs):
        rows = []
        for exit_addr in exits:
            row = 0
            for a, b in quadratic[exit_addr]:
                if u == a:
                    row |= 1 << b
                if u == b:
                    row |= 1 << a
            rows.append(row)
        contractions[addr] = rank(rows)
    return contractions


def verify(inputs, exits, events):
    expected = {addr: result['output_derivative_rank']
                for addr, result in replay(inputs, exits, events).items()}
    actual = direct_derivatives(inputs, exits, events)
    assert {addr: actual[addr] for addr in expected} == expected
    return len(expected)


def main():
    attempts = ROOT.parent.parent
    trace_file = next(attempts.glob('attempt_0323_*/work/traces448.json'))
    paths = json.loads(trace_file.read_text())['paths']
    reroutes = json.loads((ROOT / 'capture_reroute.json').read_text())
    checked = 0
    for path, result in zip(paths, reroutes, strict=True):
        checked += verify(path['inputs'], path['exits'], path['events'])
        targets = replay(path['inputs'], path['exits'], path['events'])
        domains = result['domains']
        for destinations in product(*domains.values()):
            trace = [event.copy() for event in path['events']]
            for address, dest in zip(domains, destinations, strict=True):
                index = targets[int(address)]['capture'][0] - 1
                trace[index][1] = dest
            checked += verify(path['inputs'], path['exits'], trace)
    irs = (ROOT.parent / 'candidate/best_4x4.ir',
           next(attempts.glob('attempt_0112_*/work/best_r25.ir')))
    for path in irs:
        checked += verify(*read_ir(path))
    print(f'Independent monomial replay agreed on {checked} derivative ranks.')


if __name__ == '__main__':
    main()
