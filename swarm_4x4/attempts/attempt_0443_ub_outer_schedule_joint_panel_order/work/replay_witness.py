"""Record or replay the final schedule relative to its search anchor."""
import argparse
import json
from pathlib import Path

from profile_dp import SWARM, WORK, ea

ANCHOR = SWARM / "attempts/attempt_0382_ub_outer_schedule_joint_panel_order/work/best.ir"


def signatures(pg):
    tags = {i: ("input", i) for i in range(32)}
    for op in pg.ops:
        tags[op.dest] = (op.code, tuple(tags[v] for v in op.srcs))
    return tags


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--record",type=Path)
    parser.add_argument("--output",type=Path,default=WORK/"replay.ir")
    args = parser.parse_args()
    anchor,_ = ea.parse_ir_to_ssa(ANCHOR.read_text())
    witness = WORK/"witness.json"
    if args.record:
        candidate,address = ea.parse_ir_to_ssa(args.record.read_text())
        old = signatures(anchor)
        new = signatures(candidate)
        assert len(set(old.values())) == len(old)
        lookup = {old[op.dest]: i for i,op in enumerate(anchor.ops)}
        order = [lookup[new[op.dest]] for op in candidate.ops]
        tiers = [ea.addr_cost(address[v]) for v in range(len(address))]
        witness.write_text(json.dumps({"order":order,"tiers":tiers})+"\n")
    data = json.loads(witness.read_text())
    assert sorted(data["order"]) == list(range(len(anchor.ops)))
    ops = [anchor.ops[i] for i in data["order"]]
    trace = ea.canonicalize_ssa(ea.SSAProgram(ops,anchor.outputs))
    n,birth,end,reads,_,_ = ea.extract_liveness_and_cliques(trace)
    alloc = ea.color_tiers_fast(n,birth,end,reads,data["tiers"])
    ir = ea.emit_ir_from_ssa(trace,alloc)
    print("score",ea.verify_and_score_ir(ir),"span",sum(e-b for b,e in zip(birth,end)))
    args.output.write_text(ir)


if __name__=="__main__":
    main()
