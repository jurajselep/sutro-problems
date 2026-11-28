"""Quotient Hall cut with optional cancellation direction in a fixed linear history."""
import itertools
import json
from pathlib import Path

ATTEMPTS = Path(__file__).resolve().parents[2]
ANCHORS = next(ATTEMPTS.glob("attempt_0227_*/work"))


def wedge(a, b):
    out = 0
    while bits := a | b:
        i = bits.bit_length() - 1
        bit = 1 << i
        a_high, b_high = bool(a & bit), bool(b & bit)
        a &= bit - 1
        b &= bit - 1
        out ^= ((b if a_high else 0) ^ (a if b_high else 0)) << (i * (i - 1) // 2)
    return out


def insert(basis, value):
    while value:
        pivot = value.bit_length()
        if pivot not in basis:
            basis[pivot] = value
            return
        value ^= basis[pivot]


def make_basis(values):
    basis = {}
    for value in values:
        insert(basis, value)
    return basis


def targets():
    return [sum(wedge(1 << (4*i+k), 1 << (16+4*k+j)) for k in range(4))
            for i, j in itertools.product(range(4), repeat=2)]


def stages(data, cancel):
    mem = {address: 1 << (address - 1) for address in range(1, 33)}
    yield mem.copy()
    for op, dst, *src in data["ops"]:
        if op == "cancel":
            mem[dst] = cancel[src[0]]
        elif op == "copy":
            mem[dst] = mem[src[0]]
        elif op == "add":
            mem[dst] = mem[src[0]] ^ mem[src[1]]
        else:
            raise ValueError(op)
        yield mem.copy()


def quotient_cut(history, size, outputs):
    groups = [set(), set()]
    for mem in history:
        for a, b in itertools.combinations(mem, 2):
            price = (a > size) + (b > size)
            if price < 2:
                groups[price].add(tuple(sorted((mem[a], mem[b]))))
    basis = {}
    required = []
    for group in groups:
        for a, b in group:
            insert(basis, wedge(a, b))
        extension = basis.copy()
        for output in outputs:
            insert(extension, output)
        required.append(len(extension) - len(basis))
    return required


def robust_cut(data, size):
    # Independent fresh aliases show which addresses depend on the cancellation.
    magic = 1 << 32
    history = list(stages(data, [magic]))
    partners = [set(), set()]
    fixed_pairs = [set(), set()]
    for mem in history:
        for a, b in itertools.combinations(mem, 2):
            price = (a > size) + (b > size)
            if price == 2:
                continue
            x, y = mem[a], mem[b]
            if y & magic:
                x, y = y, x
            if x & magic:
                # (u+x') ∧ (u+y') differs from x' ∧ y' by u ∧ (x'+y').
                partners[price].add((x ^ y) & (magic - 1) if y & magic else y)
            fixed_pairs[price].add((x & (magic - 1), y & (magic - 1)))
    basis = {}
    cuts = []
    for fixed, variable in zip(fixed_pairs, partners):
        for a, b in fixed:
            insert(basis, wedge(a, b))
        for b in make_basis(variable).values():
            for coordinate in range(32):
                insert(basis, wedge(1 << coordinate, b))
        extension = basis.copy()
        for output in targets():
            insert(extension, output)
        cuts.append(len(extension) - len(basis))
    return cuts


if __name__ == "__main__":
    for file in sorted(ANCHORS.glob("anchor-*.json")):
        data = json.loads(file.read_text())
        limits = {4: data["row"][4], 9: data["row"][10] - 31}
        for size, limit in limits.items():
            if file.stem == "anchor-171":
                robust = robust_cut(data, size)
                profiles = [quotient_cut(stages(data, [mask]), size, targets())
                            for mask in [0, *(1 << i for i in range(32))]]
                print(file.stem, size, "arbitrary", robust, "basis min",
                      min(map(sum, profiles)), "budget", limit, flush=True)
            else:
                if any(op[0] == "cancel" for op in data["ops"]) and "masks" not in data:
                    continue
                cut = quotient_cut(stages(data, data.get("masks", [])), size, targets())
                print(file.stem, size, cut, "budget", limit, flush=True)
