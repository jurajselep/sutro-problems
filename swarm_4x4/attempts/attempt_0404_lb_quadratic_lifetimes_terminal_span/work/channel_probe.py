"""Verify paired-read channel certificates at the last full pure-read cut."""
import sys
from itertools import combinations
from pathlib import Path

from matmul import score_4x4

LINEAR = (1 << 32) - 1
PAIRS = list(combinations(range(32), 2))


def insert(basis, value):
    while value:
        pivot = value.bit_length() - 1
        if pivot not in basis:
            basis[pivot] = value
            return
        value ^= basis[pivot]


def rank(values):
    basis = {}
    for value in values:
        insert(basis, value)
    return len(basis)


def dot(a, b):
    return (a & b).bit_count() % 2


def handles(values):
    return [j for j, value in enumerate(values) if value & ~LINEAR == 0]


def project(value, dual):
    derivative = 0
    q = value >> 32
    while q:
        low = q & -q
        i, j = PAIRS[low.bit_length() - 1]
        if dual >> i & 1:
            derivative ^= 1 << j
        if dual >> j & 1:
            derivative ^= 1 << i
        q ^= low
    return (derivative << 32) | (value & LINEAR)


def replay(path):
    source = path.read_text()
    score = score_4x4(source)
    lines = source.splitlines()
    memory = dict(zip(map(int, lines[0].split(",")), range(32)))
    outputs = list(map(int, lines[-1].split(",")))
    values = [1 << i for i in range(32)]
    before = []
    ops = []
    for line in lines[1:-1]:
        op, fields = line.split()
        dest, *src = map(int, fields.split(","))
        read = [values[memory[a]] for a in src]
        version = len(values)
        before.append(memory.copy())
        ops.append((op, dest, src, read, version))
        if op == "mul":
            a, b = read
            assert a == 0 or b == 0 or (a | b) <= LINEAR
            value = sum(((((a >> i) & (b >> j)) ^ ((a >> j) & (b >> i))) & 1)
                        << (32 + k) for k, (i, j) in enumerate(PAIRS))
        else:
            value = read[0] ^ (read[1] if len(read) == 2 else 0)
        values.append(value)
        memory[dest] = version
    return score, ops, before, values, outputs, memory


def barrier_deficit(ops, cut, before, values, outputs, final, threshold):
    """Recheck paired-channel gains against the read-barrier residual baseline."""
    shadow = {}
    generators = []
    wants = []
    pairs = 0

    for op, dest, src, reads, version in ops[cut:]:
        pure = handles(reads)
        paid = [j for j, address in enumerate(src) if address > threshold]
        free = [shadow.get(address, 0) if address <= threshold else 0 for address in src]
        wants.extend(reads[j] ^ free[j] for j in pure)
        if op in ("add", "sub") and len(paid) == 2 and not pure:
            pairs += 1
            generators.append(reads[0] ^ reads[1])
        else:
            generators.extend(reads[j] for j in paid)
        if dest <= threshold:
            shadow[dest] = values[version] if op == "mul" else (
                free[0] ^ (free[1] if len(free) == 2 else 0))

    for address in outputs:
        value = values[final[address]]
        if address > threshold:
            wants.append(value)
            generators.append(value)
        else:
            wants.append(value ^ shadow.get(address, 0))

    base = [values[version] for address, version in before[cut].items()
            if address <= threshold]
    assert rank(base + generators + wants) == rank(base + generators)
    deficit = rank(base + wants) - rank(base)
    return deficit, pairs


def critical_cut(ops):
    suffix = {}
    for cut in reversed(range(len(ops))):
        after = suffix.copy()
        reads = ops[cut][3]
        for j in handles(reads):
            insert(suffix, reads[j])
        if len(suffix) == 32:
            break
    else:
        raise AssertionError("No full pure-read cut")
    return cut, after


def certify(path):
    score, ops, before, values, outputs, final = replay(path)
    cut, after = critical_cut(ops)
    free = set(range(32)) - after.keys()
    dual_basis = []
    for index in sorted(free):
        dual = 1 << index
        for pivot, row in sorted(after.items()):
            dual ^= dot(row, dual) << pivot
        assert all(dot(dual, row) == 0 for row in after.values())
        dual_basis.append(dual)
    duals = [0]
    for dual in dual_basis:
        duals += [d ^ dual for d in duals]
    rows = []
    barrier = []
    for threshold in (16, 25):
        best = None
        for dual in duals[1:]:
            # Every cut value read from a cheap cell contributes at most one channel.
            cheap = {a: project(values[v], dual) for a, v in before[cut].items()
                     if a <= threshold}
            known = cheap.copy()
            live_cheap = set()
            generators = []
            wants = []
            pairs = []
            actual = 0
            for time, (op, dest, src, reads, version) in enumerate(ops[cut:], cut):
                projected = [project(v, dual) for v in reads]
                pure = handles(reads)
                wants.extend(projected[j] for j in pure)
                paid = [j for j, a in enumerate(src) if a > threshold]
                actual += len(paid)
                pair = op in ("add", "sub") and len(paid) == 2 and not pure
                if pair:
                    pairs.append(time + 1)
                    generators.append(projected[0] ^ projected[1])
                else:
                    generators.extend(projected[j] for j in paid)
                for j, a in enumerate(src):
                    if a <= threshold:
                        assert known[a] == projected[j]
                        if a in cheap:
                            live_cheap.add(a)
                result = project(values[version], dual)
                if op == "mul":
                    if time == cut:
                        generators.append(result)
                    else:
                        assert result == 0
                else:
                    assert result == projected[0] ^ (projected[1] if len(src) == 2 else 0)
                if dest <= threshold:
                    known[dest] = result
                    cheap.pop(dest, None)
            for a in outputs:
                value = project(values[final[a]], dual)
                wants.append(value)
                if a > threshold:
                    actual += 1
                    generators.append(value)
                else:
                    assert known[a] == value
                    if a in cheap:
                        live_cheap.add(a)
            seed = project(values[ops[cut][-1]], dual) if ops[cut][0] == "mul" else 0
            base = [seed] + [project(values[before[cut][a]], dual) for a in live_cheap]
            assert len(generators) <= actual - len(pairs) + (ops[cut][0] == "mul")
            assert rank(base + generators + wants) == rank(base + generators)
            deficit = rank(base + wants) - rank(base)
            assert rank(wants) >= 36
            pre = sum(a > threshold for _, _, src, _, _ in ops[:cut] for a in src)
            assert deficit + len(pairs) <= actual
            record = (pre + deficit, pre + deficit + len(pairs), pre + actual, pairs)
            if best is None or record[0] > best[0]:
                best = record
        rows.append(best)
        deficit, count = barrier_deficit(ops, cut, before, values, outputs, final, threshold)
        assert count == len(best[3])
        assert pre + deficit + count <= best[2]
        barrier.append((pre + deficit, pre + deficit + count))
    print(path.name, score, "cut", cut, "R16/R25 (baseline, paired, actual, steps)", *rows, "barrier (baseline, paired)", *barrier)
    return rows, barrier


if __name__ == "__main__":
    for path in map(Path, sys.argv[1:]):
        certify(path)
