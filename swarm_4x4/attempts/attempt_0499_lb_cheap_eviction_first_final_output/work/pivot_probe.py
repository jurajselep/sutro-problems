"""Independently replay physical versions and full alternating contractions."""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[4]))
from matmul import score_4x4

CAP = 25
MATRIX_A = (1 << 16) - 1
MATRIX_B = MATRIX_A << 16


def bits(word):
    while word:
        bit = word & -word
        yield bit.bit_length() - 1
        word ^= bit


def insert(basis, vector):
    while vector:
        bit = vector.bit_length() - 1
        if bit not in basis:
            basis[bit] = vector
            return
        vector ^= basis[bit]


def reduce(basis, vector):
    for bit in sorted(basis, reverse=True):
        if vector >> bit & 1:
            vector ^= basis[bit]
    return vector


def nullspace(basis):
    out = []
    for free in sorted(set(range(32)) - basis.keys()):
        vector = 1 << free
        for pivot, row in sorted(basis.items()):
            if (vector & row).bit_count() % 2:
                vector |= 1 << pivot
        out += [v ^ vector for v in out] + [vector]
    return out


def contract(quad, selector):
    out = 0
    for i, row in enumerate(quad):
        out |= ((row & selector).bit_count() % 2) << i
    return out


def addresses(line):
    return [int(a) for a in line.split()[-1].split(",")]


def pivot_probe(path):
    ir = path.read_text()
    lines = ir.strip().splitlines()
    score = score_4x4(ir)
    state = {a: (0, a) for a in addresses(lines[0])}
    zero = (0,) * 32
    values = {version: (1 << i, zero) for i, version in enumerate(state.values())}
    original_values = {a: values[version] for a, version in state.items()}
    events = []
    exit_high = sum(a > CAP for a in addresses(lines[-1]))
    high_count = exit_high
    for step, text in enumerate(lines[1:-1], 1):
        op = text.split()[0]
        dest, *srcs = addresses(text)
        args = [state[a] for a in srcs]
        x, qx = values[args[0]]
        if op == "copy":
            result = x, qx
        else:
            y, qy = values[args[1]]
            if op == "mul":
                result = 0, tuple((y if x >> i & 1 else 0) ^
                                  (x if y >> i & 1 else 0) for i in range(32))
            else:
                result = x ^ y, tuple(a ^ b for a, b in zip(qx, qy))
        version = step, dest
        events.append((op, dest, version, state.get(dest), args))
        state[dest] = version
        values[version] = result
        high_count += sum(a > CAP for a in srcs)

    outs = [state[a] for a in addresses(lines[-1])]
    last = dict.fromkeys(outs, len(events) + 1)
    pure = {}
    cut = None
    for op, dst, new, old, args in reversed(events):
        if new in last:
            for version in args:
                last.setdefault(version, new[0])
        prior = pure.copy()
        for version in args:
            ln, quad = values[version]
            if quad == zero:
                insert(prior, ln)
        if cut is None and len(prior) == 32:
            cut = op, new, old, args, pure
        pure = prior

    op, new, old, args, pure = cut
    suffix_high = exit_high + sum(v[1] > CAP for event in events[new[0] - 1:] for v in event[4])
    selectors = nullspace(pure)
    checks = []
    for selector in selectors:
        image = {}
        for v in outs:
            insert(image, contract(values[v][1], selector))
        pivot_contraction = contract(values[new][1], selector)
        side = MATRIX_A if not selector & MATRIX_B else MATRIX_B if not selector & MATRIX_A else 0
        offspan = bool(reduce(image, pivot_contraction))
        offside = list(bits(side & pivot_contraction))
        if offspan or len(image) > 4:
            assert suffix_high >= 11
        checks.append((list(bits(selector)), len(image), offspan, offside))
    first = None
    for _, dest, new_version, old_version, _ in events:
        if (dest <= CAP and dest in original_values and old_version in last
                and values[old_version] == original_values[dest]
                and values[new_version] != original_values[dest]):
            first = new_version, last[old_version]
            break
    print(f"{path.name} cost={score} high={high_count} suffix_high={suffix_high} "
          f"first_overwrite_and_last_read={first} "
          f"pivot={new} in_place={old in args} operand_last_reads={[last.get(v) for v in args]} "
          f"pure_rank_after={len(pure)} checks={checks}")
    return high_count, checks


def build_control(source, target, original, replacement):
    lines = source.read_text().splitlines()
    head = lines.index(original)
    lines[head:head + 1] = replacement
    target.write_text("\n".join(lines) + "\n")
    return target


if __name__ == "__main__":
    incumbent = Path("candidate/best_4x4.ir")
    low_high = next(Path("../..").glob("attempts/attempt_0112*/work/best_r25.ir"))
    relay = next(Path("../..").glob("attempts/attempt_0438*/work/clean_relay.ir"))
    controls = (
        build_control(incumbent, Path("work/mixed_pivot.ir"), "mul 16,1,4",
                      ["mul 45,1,5", "add 46,4,5", "mul 16,1,46", "sub 16,16,45"]),
        build_control(low_high, Path("work/mixed_inplace.ir"), "mul 1,1,13",
                      ["mul 24,1,3", "add 25,13,3", "mul 1,1,25", "sub 1,1,24"]),
    )
    for control in controls:
        high, checks = pivot_probe(control)
        assert high >= 11
        assert any(rank == 4 and outside and offside for _, rank, outside, offside in checks)
    for control in (incumbent, low_high, relay):
        _, checks = pivot_probe(control)
        assert all(rank == 4 and not outside for _, rank, outside, _ in checks)
    frontier = next(Path("../..").glob("attempts/attempt_0250*/work/minimum-rows.log"))
    rows = [tuple(map(int, line.split())) for line in frontier.read_text().splitlines()[4:]]
    assert len(rows) == 21 and all(len(row) == 14 and row[12] == 10 for row in rows)
    print("cap-448 rows:", len(rows), "compatible with the conditional R25 >= 11:", sum(
        row[12] >= 11 for row in rows))
    for arg in sys.argv[1:]:
        pivot_probe(Path(arg))
