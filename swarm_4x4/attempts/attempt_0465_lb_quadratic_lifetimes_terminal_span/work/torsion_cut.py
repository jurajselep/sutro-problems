"""Exact read floors from the order of a quadratic coefficient module modulo four."""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(next(Path("..").glob("attempt_0277_*/work")).resolve()))
from prime_cut import combine, multiply, quad, rank, score_4x4


def subtract_multiple(row, pivot, scale):
    for key, value in pivot.items():
        entry = (row.get(key, 0) - scale * value) % 4
        if entry:
            row[key] = entry
        else:
            row.pop(key, None)


def log_order(vectors):
    """Unit pivots contribute Z/4; their kernel is spanned by even remainders."""
    pivots = []
    even = []
    for vector in vectors:
        row = {k: v % 4 for k, v in vector.items() if v % 4}
        for key, pivot in pivots:
            if row.get(key):
                subtract_multiple(row, pivot, row[key])
        key = next((k for k, v in row.items() if v % 2), None)
        if key is not None:
            pivots.append((key, {k: (v * row[key]) % 4 for k, v in row.items()}))
        elif row:
            even.append(row)
    # Later unit pivots can remove coefficients from the stored even rows.
    for row in even:
        for key, pivot in pivots:
            if row.get(key):
                subtract_multiple(row, pivot, row[key])
    return 2 * len(pivots) + rank([{k: v // 2 for k, v in row.items()} for row in even], 2)


def module_floor(free, demand):
    doubled = [{k: 2 * v for k, v in row.items()} for row in demand]
    return log_order(free + demand) - log_order(free + doubled)


def probe(path):
    source = path.read_text()
    inputs, *ops, exits = source.strip().splitlines()
    memory = {addr: {(i,): 1} for i, addr in enumerate(map(int, inputs.split(",")))}
    outputs = list(map(int, exits.split(",")))
    states, products, reads, last_write = [memory.copy()], [], [], {}
    for line in ops:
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
        states.append(memory.copy())
        reads.append(addresses)
        last_write[dst] = len(reads)

    targets = [memory[a] for a in outputs]
    assert targets == [
        {(4*i+k, 16+4*k+j): 1 for k in range(4)}
        for i in range(4) for j in range(4)
    ]
    print(path.name, "score", score_4x4(source), flush=True)
    for tier in (1, 4, 9, 16, 25):
        actual = sum(a > tier for rr in reads for a in rr)
        prefix = 0
        best = [0, 0, 0]
        strict = []
        for cut, state in enumerate(states):
            stable = [quad(state[a]) for a in outputs if last_write[a] <= cut]
            free = [quad(v) for a, v in state.items() if a <= tier] + stable + products[cut:]
            fields = [rank(free + targets, p) - rank(free, p) for p in (2, 3)]
            floor = module_floor(free, targets)
            limits = [*fields, floor]
            assert fields[0] <= floor and all(prefix + v <= actual for v in limits)
            if len(stable) < len(outputs):
                best = [max(old, prefix + new) for old, new in zip(best, limits)]
            if floor > max(fields):
                strict.append((cut, *limits))
            if cut < len(reads):
                prefix += sum(a > tier for a in reads[cut])
        print(tier, "strict cuts", len(strict), strict[-3:], "best open", best,
              "actual", actual, flush=True)


if __name__ == "__main__":
    for name in sys.argv[1:]:
        probe(Path(name))
