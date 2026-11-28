"""Project the singleton 672 witness in its original physical layout."""
from encode import (
    HERE, SSAOp, SSAProgram, canonicalize_ssa, emit_ir_from_ssa, parse_ir_to_ssa,
    solve_tier_exact, verify_and_score_ir,
)


def main():
    ir = (HERE / "best-partial.ir").read_text()
    trace, addresses = parse_ir_to_ssa(ir)
    definitions = {op.dest: op for op in trace.ops}
    decoder, = [op for op in trace.ops if op.code == "sub"]
    left, donor = map(definitions.__getitem__, decoder.srcs)
    assert left.code == donor.code == "mul"
    form, = [definitions[src] for src in left.srcs
             if src in definitions and definitions[src].code == "add"]

    def input_of(value):
        while value >= 32:
            op = definitions[value]
            assert op.code == "copy"
            value, = op.srcs
        return value

    donor_inputs = {input_of(src) for src in donor.srcs}
    receiver, = [src for src in form.srcs if input_of(src) not in donor_inputs]
    replacement = {form.dest: (receiver,), decoder.dest: (left.dest,)}
    raw = SSAProgram([
        SSAOp("copy", op.dest, replacement[op.dest]) if op.dest in replacement else op
        for op in trace.ops
    ], trace.outputs)
    projection = emit_ir_from_ssa(raw, addresses)
    score = verify_and_score_ir(projection)
    print("same-layout score", score, "encoding score", verify_and_score_ir(ir))
    (HERE / "projected-witness.ir").write_text(projection)
    reduced = canonicalize_ssa(raw)
    allocation, cost, exact = solve_tier_exact(reduced, max_tier=8, time_limit=2)
    assert exact and allocation
    print("recolored score", cost)
    assert verify_and_score_ir(emit_ir_from_ssa(reduced, allocation)) == cost


if __name__ == "__main__":
    main()
