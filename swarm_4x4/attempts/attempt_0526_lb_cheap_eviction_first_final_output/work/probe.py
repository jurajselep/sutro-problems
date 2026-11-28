"""Replay exact monomials mod 2, retaining squares through the pivot."""
from itertools import product
from pathlib import Path
import runpy
import sys

sys.dont_write_bytecode = True
root = Path(__file__).resolve().parents[3]
helpers = runpy.run_path(str(next(root.glob("attempts/attempt_0499*/work/pivot_probe.py"))))
insert, nullspace, contract, reduce = (helpers[k] for k in ("insert", "nullspace", "contract", "reduce"))
addresses, score = (helpers[k] for k in ("addresses", "score_4x4"))


def odd_monomials(lhs, rhs):
    result = set()
    for a, b in product(lhs, rhs):
        result.symmetric_difference_update([tuple(sorted(a + b))])
    return result


def pair_census():
    selector, target = 1, 0b110
    on_target = []
    hits = []
    for x, y in product(range(1, 16), repeat=2):
        if x == y:
            continue
        contraction = (y if x & selector else 0) ^ (x if y & selector else 0)
        if contraction and not contraction & ~target:
            on_target.append((x, y))
            if x & y & selector:
                hits.append((x, y))
    assert (1, 3) in hits
    assert len(on_target) == 3 * len(hits)
    print(f"Small model: {len(hits)} of {len(on_target)} on-target ordered pairs "
          "separate the tests (210 pairs enumerated).")


def replay(path):
    lines = path.read_text().splitlines()
    state = {a: {(i,)} for i, a in enumerate(addresses(lines[0]))}
    events = []
    for line in lines[1:-1]:
        op = line.split()[0]
        dst, *src = addresses(line)
        vals = [state[a] for a in src]
        out = vals[0] if op == "copy" else (
            odd_monomials(*vals) if op == "mul" else vals[0] ^ vals[1])
        state[dst] = out
        events.append((op, dst, src, vals, out))
    exits = addresses(lines[-1])
    outs = [state[a] for a in exits]
    pure = {}
    for index in reversed(range(len(events))):
        op, dst, src, vals, out = events[index]
        before = pure.copy()
        for v in vals:
            # Match the prior alternating projection, including square-only forms.
            if not any(len(m) == 2 and m[0] != m[1] for m in v):
                insert(before, sum(1 << m[0] for m in v if len(m) == 1))
        if len(before) == 32:
            break
        pure = before
    assert op == "mul"
    selector, = nullspace(pure)

    def evaluate(v):
        return sum(all(selector >> x & 1 for x in m) for m in v if len(m) == 2) % 2

    def derivative(v):
        matrix = [0] * 32
        for m in v:
            if len(m) == 2 and m[0] != m[1]:
                a, b = m
                matrix[a] ^= 1 << b
                matrix[b] ^= 1 << a
        return contract(matrix, selector)

    image = {}
    for v in outs:
        assert not evaluate(v)
        insert(image, derivative(v))
    assert all(not evaluate(v) for kind, _, _, _, v in events[index + 1:] if kind == "mul")
    high = sum(a > 25 for _, _, src, _, _ in events[index:] for a in src) + sum(a > 25 for a in exits)
    old_trigger = len(image) > 4 or bool(reduce(image, derivative(out)))
    evaluation = evaluate(out)
    print(f"{path.name}: cost={score(path.read_text())} pivot={index+1} dst={dst} "
          f"selector={selector:#x} target_rank={len(image)} contraction={derivative(out):#x} "
          f"old_trigger={old_trigger} evaluation={evaluation} suffix_high={high}")
    return old_trigger, evaluation, high


def change_input_basis(source, path):
    """Replace B column 1 by B column 1 + column 0, undo at the exits."""
    inputs, *ops, outputs = source.read_text().splitlines()
    inp, out = addresses(inputs), addresses(outputs)
    init = [f"add {inp[17 + k*4]},{inp[17 + k*4]},{inp[16 + k*4]}" for k in range(4)]
    finish = [f"sub {out[1 + i*4]},{out[1 + i*4]},{out[i*4]}" for i in range(4)]
    path.write_text("\n".join([inputs, *init, *ops, *finish, outputs]) + "\n")


def count_row_boundary_screen():
    """Test projected compatibility, including the unresolved square-free branch."""
    frontier = next(root.glob("attempts/attempt_0261*/work/selected448.txt"))
    rows = [tuple(map(int, line.split())) for line in frontier.read_text().splitlines()]
    independent = next(root.glob("attempts/attempt_0250*/work/minimum-rows.log"))
    assert rows == [tuple(map(int, line.split()))
                    for line in independent.read_text().splitlines()[4:]]
    assert len(rows) == 21 and all(len(row) == 14 and row[12] == 10 for row in rows)
    # A[0,0] at cell 1 and B[0,j] at cells 2..5.
    # Put the other 27 original inputs at cells 6..32, save the first three
    # contractions at 33..35, and overwrite cell 1 with the fourth product.
    # All 35 entry vectors plus that free product give 36 independent ports.
    state = [1 << i for i in range(35)]
    pivots = [(1 << 35, False), (1 << 35, True)]
    for seed, both_odd in pivots:
        basis = {}
        for x in state + [seed]:
            insert(basis, x)
        assert len(basis) == 36
        need = [sum(a > t for a in range(1,36)) for t in (4,9,16,25)]
        if both_odd:
            need[-1] = 11
        survivors = sum(all(have >= minimum for have, minimum in zip(
            [sum(row[3:6]) + row[9], *row[10:13]], need, strict=True)) for row in rows)
        print(f"Cap-448 cumulative projection, both pivot sources odd={both_odd}: "
              f"{survivors}/{len(rows)} rows fit {need}.")


if __name__ == "__main__":
    pair_census()
    base = Path("candidate/best_4x4.ir")
    control = Path("work/square_control.ir")
    control.write_text(base.read_text().replace("mul 16,1,4\n", 
        "mul 45,1,1\nadd 46,1,4\nmul 16,1,46\nsub 16,16,45\n", 1))
    assert replay(base)[:2] == (False, 0)
    old, evaluation, high = replay(control)
    assert (old, evaluation) == (False, 1) and high >= 11
    low_high = next(root.glob("attempts/attempt_0112*/work/best_r25.ir"))
    in_place = Path("work/square_inplace.ir")
    source = low_high.read_text()
    assert source.count("mul 1,1,13\n") == 1
    in_place.write_text(source.replace("mul 1,1,13\n",
        "mul 24,1,1\nadd 25,1,13\nmul 1,1,25\nsub 1,1,24\n", 1))
    assert replay(low_high) == (False, 0, 13)
    assert replay(in_place) == (False, 1, 13)
    dense_base = Path("work/dense_baseline.ir")
    dense_square = Path("work/dense_square.ir")
    change_input_basis(base, dense_base)
    change_input_basis(control, dense_square)
    assert replay(dense_base)[:2] == (False, 0)
    assert replay(dense_square)[:2] == (False, 1)
    count_row_boundary_screen()
