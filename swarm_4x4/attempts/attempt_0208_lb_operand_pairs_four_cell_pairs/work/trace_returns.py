"""Independently count returns of the parity projection on physical traces."""
from pathlib import Path

def product(left, right):
    result = set()
    for x in left:
        for y in right:
            term = tuple(sorted(x + y))
            result.symmetric_difference_update({term})
    return result

def replay(addresses, lines, tier):
    memory = {addr: {(i,)} for i, addr in enumerate(addresses)}

    def available():
        result = set()
        for addr in range(1, tier + 1):
            poly = memory.get(addr, ())
            bad = any(len(term) == 2 and term[0] != term[1] for term in poly)
            mask = sum(1 << term[0] for term in poly if len(term) == 1)
            if not bad and mask:
                result.add(mask)
        return result

    current = available()
    seen = current.copy()
    returns = []
    for idx, line in enumerate(lines):
        op, params = line.split()
        dst, *src = map(int, params.split(','))
        vals = [memory[a] for a in src]
        if op == 'copy':
            memory[dst] = vals[0]
        elif op == 'mul':
            memory[dst] = product(*vals)
        else:
            assert op in ('add', 'sub')
            memory[dst] = vals[0] ^ vals[1]
        nxt = available()
        returned = (nxt & seen) - current
        assert len(returned) <= 1
        if returned:
            returns.append((idx, op, returned.pop()))
        current = nxt
        seen.update(current)
    return returns

if __name__ == '__main__':
    lines = Path('candidate/best_4x4.ir').read_text().splitlines()
    addresses = list(map(int, lines[0].split(',')))
    for tier in (4, 9):
        events = replay(addresses, lines[1:-1], tier)
        print('frozen, tier', tier, 'returns', len(events), events)
    ops = ['add 4,1,2', 'copy 4,5', 'add 4,1,2', 'copy 4,5', 'sub 4,1,2']
    events = replay(range(1, 6), ops, 4)
    assert events == [(2, 'add', 3), (3, 'copy', 16), (4, 'sub', 3)]
    print('recomputation control, tier 4:', events)
