from collections import Counter
from pathlib import Path
import sys

from matmul import score_4x4


def combine(left, right, sign=1):
    result = left.copy()
    for key, value in right.items():
        result[key] = result.get(key, 0) + sign * value
        if not result[key]:
            del result[key]
    return result


def multiply(left, right):
    result = Counter()
    for i, a in left.items():
        for j, b in right.items():
            assert len(i) == len(j) == 1
            result[tuple(sorted(i + j))] += a*b
    return {k: v for k, v in result.items() if v}


def quad(poly):
    return {k: v for k, v in poly.items() if len(k) == 2}


def rank(vectors, prime):
    pivots = {}
    for vector in vectors:
        row = {k: v % prime for k, v in vector.items() if v % prime}
        while row:
            index = min(row)
            if index not in pivots:
                inverse = pow(row[index], -1, prime)
                pivots[index] = {k: v*inverse % prime for k, v in row.items()}
                break
            scale = row[index]
            for k, v in pivots[index].items():
                entry = (row.get(k, 0) - scale*v) % prime
                if entry:
                    row[k] = entry
                else:
                    row.pop(k, None)
    return len(pivots)


def probe(path):
    source = path.read_text()
    lines = source.strip().splitlines()
    inputs = list(map(int, lines[0].split(",")))
    outputs = list(map(int, lines[-1].split(",")))
    memory = {addr: {(i,): 1} for i, addr in enumerate(inputs)}
    snapshots, products, reads, last_write = [memory.copy()], [], [], {}
    for line in lines[1:-1]:
        op, args = line.split()
        dst, *addresses = map(int, args.split(","))
        operands = [memory[a] for a in addresses]
        if op == "mul":
            memory[dst] = multiply(*operands)
        elif op == "copy":
            memory[dst] = operands[0]
        else:
            assert op in {"add", "sub"}
            memory[dst] = combine(*operands, 1 if op == "add" else -1)
        products.append(quad(memory[dst]) if op == "mul" else {})
        reads.append(addresses)
        snapshots.append(memory.copy())
        last_write[dst] = len(reads)

    targets = [memory[a] for a in outputs]
    assert targets == [
        {(4*i+k, 16+4*k+j): 1 for k in range(4)}
        for i in range(4) for j in range(4)
    ]
    print(path.name, "score", score_4x4(source))
    strict_total = 0
    for tier in (1, 4, 9, 16, 25):
        actual = sum(a > tier for rr in reads for a in rr)
        prefix = 0
        strict = []
        best_open = [0, 0]
        for cut, snapshot in enumerate(snapshots):
            stable = [quad(snapshot[a]) for a in outputs if last_write[a] <= cut]
            free = [quad(v) for a, v in snapshot.items() if a <= tier] + stable + products[cut:]
            floors = [rank(free + targets, p) - rank(free, p) for p in (2, 3)]
            for i, floor in enumerate(floors):
                assert prefix + floor <= actual
                if len(stable) < len(outputs):
                    best_open[i] = max(best_open[i], prefix + floor)
            if floors[1] > floors[0]:
                strict.append((cut, *floors))
            if cut < len(reads):
                prefix += sum(a > tier for a in reads[cut])
        strict_total += len(strict)
        print(tier, "strict", len(strict), "last", strict[-3:],
              "best before all exits settle", best_open, "actual instruction reads", actual)
    return strict_total


if __name__ == "__main__":
    totals = [probe(Path(filename)) for filename in sys.argv[1:]]
    print("traces", len(totals), "strict traces", sum(n > 0 for n in totals),
          "strict cut/tier pairs", sum(totals))
