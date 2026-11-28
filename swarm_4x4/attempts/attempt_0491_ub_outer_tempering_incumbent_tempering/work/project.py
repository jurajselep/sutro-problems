"""Replay the same-address projection for a saved exchange witness."""
import argparse
from collections import Counter

from exchange import WORK, transform
from exact_alloc import addr_cost, emit_ir_from_ssa, parse_ir_to_ssa, verify_and_score_ir


def reads_by_kind(trace, addresses):
    totals = Counter()
    for op in trace.ops:
        totals[op.code] += sum(addr_cost(addresses[src]) for src in op.srcs)
    totals["exit"] = sum(addr_cost(addresses[out]) for out in trace.outputs)
    return dict(totals)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("witness")
    parser.add_argument("plan", nargs=4, type=int)
    args = parser.parse_args()
    control, physical = parse_ir_to_ssa((WORK / "control.ir").read_text())
    encoded_ir = (WORK / args.witness).read_text()
    exchange, assignment = parse_ir_to_ssa(encoded_ir)
    assert exchange == transform(control, args.plan, "sum")
    two_copies = transform(control, args.plan, "double")
    projected_ir = emit_ir_from_ssa(two_copies, assignment)
    control_score = verify_and_score_ir((WORK / "control.ir").read_text())
    encoded_score = verify_and_score_ir(encoded_ir)
    projected_score = verify_and_score_ir(projected_ir)
    encode_gap, decode_gap = args.plan[2:]
    encode, decode = exchange.ops[encode_gap], exchange.ops[decode_gap+1]
    assert encode.code == "add" and decode.code == "sub"
    anchor_at_each = encode.srcs[0], decode.srcs[1]
    removed_reads = sum(addr_cost(assignment[v]) for v in anchor_at_each)
    assert encoded_score - projected_score == removed_reads
    (WORK / "same-layout.ir").write_text(projected_ir)
    print("control", control_score, reads_by_kind(control, physical))
    print("encoded", encoded_score, reads_by_kind(exchange, assignment))
    print("projection", projected_score, reads_by_kind(two_copies, assignment))
    print("removed", removed_reads)


if __name__ == "__main__":
    main()
