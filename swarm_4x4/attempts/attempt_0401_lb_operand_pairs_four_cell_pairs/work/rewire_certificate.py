"""Build and verify an inconsistency certificate for the no-insertion rejection."""
import json
from pathlib import Path

from carry_probe import carry, parse, replay


def certify(original, trace, expected, editable):
    observed, _ = replay(trace)
    delta = carry(observed, expected)
    columns = [carry(replay(trace, {i})[0], observed) for i in editable]
    coordinates = sorted(set(delta).union(*columns))
    rows = {
        coordinate: sum(1 << i for i, col in enumerate(columns) if coordinate in col)
        for coordinate in coordinates
    }
    basis = {}
    for j, coordinate in enumerate(coordinates):
        row = rows[coordinate]
        bit = int(coordinate in delta)
        support = 1 << j
        while row:
            lead = row.bit_length() - 1
            if lead not in basis:
                basis[lead] = row, bit, support
                break
            old_row, old_bit, old_support = basis[lead]
            row ^= old_row
            bit ^= old_bit
            support ^= old_support
        if row == 0 and bit:
            proof = [c for n, c in enumerate(coordinates) if support >> n & 1]
            assert sum(c in delta for c in proof) % 2 == 1
            assert all(sum(c in col for c in proof) % 2 == 0 for col in columns)
            print(json.dumps({
                "n_signs": len(editable),
                "rewires": [[j, op, new] for j, (op, new) in enumerate(zip(original[1], trace[1]))
                            if op != new],
                "odd_carry_coordinates": proof,
                "baseline_minus_target_sum": sum(observed[i].get(m, 0) - expected[i].get(m, 0)
                                                 for i, m in proof),
            }, indent=2))
            return
    raise AssertionError("the modified trace admits a signed lift")


base = parse(Path(__file__).with_name("winograd49.ir"))
inputs, ops, outputs = base
expected, _ = replay(base)
edit = ops.copy()
edit[72] = ("add", 105, 79, 57)
edit[91] = ("add", 124, 111, 123)
signs = [i for i, op in enumerate(ops) if op[0] in ("add", "sub")]
certify(base, (inputs, edit, outputs), expected, signs)
