"""Replay the saved schedule and tier assignment through the Sutro emitter."""
import argparse
from functools import lru_cache
import json
from pathlib import Path

from frontier import WORK, ea


def recover(control, proposal):
    original, _ = ea.parse_ir_to_ssa(control.read_text())
    target, addresses = ea.parse_ir_to_ssa(proposal.read_text())

    @lru_cache(maxsize=None)
    def match(order):
        if len(order) == len(original.ops):
            mapping = (*range(32), *(original.ops[i].dest for i in order))
            return order if tuple(mapping[v] for v in target.outputs) == original.outputs else None
        mapping = (*range(32), *(original.ops[i].dest for i in order))
        current = target.ops[len(order)]
        src = tuple(mapping[v] for v in current.srcs)
        for i, op in enumerate(original.ops):
            if i not in order and op.code == current.code and tuple(op.srcs) == src:
                result = match(order+(i,))
                if result is not None:
                    return result
        return None

    order = match(())
    assert order is not None
    tiers = [ea.addr_cost(addresses[v]) for v in range(32+len(order))]
    return {'order': order, 'tiers': tiers}


def emit(control, data):
    pg, _ = ea.parse_ir_to_ssa(control.read_text())
    order = data['order']
    assert sorted(order) == list(range(len(pg.ops)))
    reordered = ea.canonicalize_ssa(ea.SSAProgram([pg.ops[i] for i in order], pg.outputs))
    n,b,e,reads,_,_ = ea.extract_liveness_and_cliques(reordered)
    allocation = ea.color_tiers_fast(n,b,e,reads,data['tiers'])
    result = ea.emit_ir_from_ssa(reordered, allocation)
    print('score', ea.verify_and_score_ir(result), 'span', sum(y-x for x,y in zip(b,e)))
    return result


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--save', type=Path)
    p.add_argument('--out', type=Path, default=WORK/'deterministic.ir')
    args = p.parse_args()
    control = WORK/'control.ir'
    witness_path = WORK/'witness.json'
    if args.save:
        witness_path.write_text(json.dumps(recover(control, args.save))+'\n')
    args.out.write_text(emit(control, json.loads(witness_path.read_text())))
