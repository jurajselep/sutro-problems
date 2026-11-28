"""Test whether the two disjoint, individually neutral windows compose."""
from itertools import permutations

from routes import RECIPES
from twist import WORK, action_data, child, ea, certified_floor


def compose():
    text = (WORK / "control.ir").read_text()
    parent, _ = ea.parse_ir_to_ssa(text)
    parent = ea.canonicalize_ssa(parent)
    for sequence in permutations(RECIPES):
        trace = parent
        for key in sequence:
            left, right, layer, symmetry = RECIPES[key]
            tags = ea.decompile_semantics(trace)
            _, transformed = action_data(symmetry, layer, (), tags)
            trace = child(trace, tags, transformed, left, right, (False, False))
            assert trace is not None and len(trace.ops) == len(parent.ops)
        n, d = certified_floor(trace)
        location, cost, exact = ea.solve_tier_exact(trace, max_tier=8, time_limit=4)
        ir = ea.emit_ir_from_ssa(trace, location)
        assert ea.verify_and_score_ir(ir) == cost
        print(sequence, "floor", (n+d-1)//d, "score", cost, "exact", exact)
        (WORK / f"compose_{sequence[0]}.ir").write_text(ir)


if __name__ == "__main__":
    compose()
