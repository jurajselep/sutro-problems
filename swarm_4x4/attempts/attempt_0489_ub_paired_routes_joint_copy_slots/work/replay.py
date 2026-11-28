"""Reproduce and audit the strict two-cut witness."""
from collections import Counter
from math import isqrt

from twist import WORK, action_data, child, ea, certified_floor, signature, one_cut_equivalent
from routes import RECIPES


def audit(ir):
    lines = ir.strip().splitlines()
    costs = Counter()
    for line in lines[1:-1]:
        code, addresses = line.split()
        costs[code] += sum(1 + isqrt(int(addr) - 1) for addr in addresses.split(",")[1:])
    costs["exit"] += sum(1 + isqrt(int(addr) - 1) for addr in lines[-1].split(","))
    return dict(costs)


def main():
    original = (WORK / "control.ir").read_text()
    p, _ = ea.parse_ir_to_ssa(original)
    p = ea.canonicalize_ssa(p)
    tags = ea.decompile_semantics(p)
    multiplications = [tags[op.dest] for op in p.ops if op.code == "mul"]
    order = tuple((c // 4, mask.bit_length() - 1, c % 4)
                  for _, c, mask in multiplications)
    left, right, layer, symmetry = RECIPES["primitive"]
    actual, transformed = action_data(symmetry, layer, order, tags)
    a = sum(op.code == "mul" for op in p.ops[:left])
    b = sum(op.code == "mul" for op in p.ops[:right])
    assert set(actual[a:b]) == set(order[a:b])
    changed = order[:a] + actual[a:b] + order[b:]
    assert not one_cut_equivalent(order, changed)
    assert all(signature(order[:cut]) != signature(changed[:cut])
               or signature(order[cut:]) != signature(changed[cut:]) for cut in range(1, 64))
    print("one-cut equivalents", 0)
    print("original middle", order[a:b])
    print("transformed middle", actual[a:b])

    trace = child(p, tags, transformed, left, right, (False, False))
    assert ea.verify_classical_ssa(trace)
    num, den = certified_floor(trace)
    assert (num + den - 1) // den == 665
    locations, score, exact = ea.solve_tier_exact(trace, max_tier=8, time_limit=4)
    assert exact and score == 665
    rebuilt = ea.emit_ir_from_ssa(trace, locations)
    assert ea.verify_and_score_ir(rebuilt) == score
    print("integer-replayed lower bound", num, "/", den)
    print("control", audit(original))
    print("witness", audit(rebuilt))
    (WORK / "replayed.ir").write_text(rebuilt)


if __name__ == "__main__":
    main()
