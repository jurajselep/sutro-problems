"""Fixed product order, all endpoints cheap, arbitrary between-product arrivals."""
from collections import defaultdict
from pathlib import Path

def minimum_breaks(products, capacity=4):
    uses = defaultdict(list)
    for t, operands in enumerate(products):
        for operand in operands:
            uses[operand].append(t)
    starts = defaultdict(list)
    for operand, times in uses.items():
        for first, last in zip(times, times[1:]):
            if first + 1 < last:
                starts[first + 1].append((last, first, operand))
    active, dropped = [], []
    for t, operands in enumerate(products):
        active = [link for link in active if link[0] > t]
        active.extend(starts[t])
        # Exchange the omitted link for any earlier-ending omitted link.
        while len(active) + len(operands) > capacity:
            farthest = max(active)
            active.remove(farthest)
            dropped.append(farthest)
    return dropped

def frozen_products():
    lines = Path('candidate/best_4x4.ir').read_text().splitlines()
    memory = {a: 1 << i for i, a in enumerate(map(int, lines[0].split(',')))}
    result = []
    for line in lines[1:-1]:
        op, args = line.split()
        dst, *src = map(int, args.split(','))
        operands = [memory[a] for a in src]
        if op == 'mul':
            assert all(x.bit_count() == 1 for x in operands)
            result.append(frozenset(operands))
        memory[dst] = operands[0] if op == 'copy' else 0 if op == 'mul' else operands[0] ^ operands[1]
    return result

if __name__ == '__main__':
    frozen = frozen_products()
    witness = minimum_breaks(frozen)
    print('frozen products', len(frozen), 'minimum forced breaks if all endpoints cheap', len(witness))
    print('first five omitted links (end, start, operand mask)', witness[:5])
    print('ordered K4,4 panel breaks', len(minimum_breaks([frozenset((i, j)) for i in range(4) for j in range(4,8)])))

def disjoint_overloads(products, capacity):
    """Earliest-ending windows with independent transition sets."""
    selected = []
    low = 0
    for hi in range(len(products)):
        for cut in range(low, hi + 1):
            before = set().union(*products[low:cut + 1])
            after = set().union(*products[cut:hi + 1])
            crossing = sorted(before & after)
            if len(crossing) > capacity:
                selected.append((low, cut, hi, [x.bit_length()-1 for x in crossing[:capacity + 1]]))
                low = hi
                break
    return selected

if __name__ == '__main__':
    windows = disjoint_overloads(frozen, 4)
    print('disjoint all-cheap overload windows (start, cut, end, input IDs):', len(windows))
    for window in windows:
        print(window)
