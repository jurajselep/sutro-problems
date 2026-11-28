"""Replay the deterministic address-one exchange from the six-fork seed."""

from pair_window import WORK, ea
from compact import orders
from coalesce import rewrite
from slot_exchange import audit


def summarize(label, program, layout):
    semantics = ea.decompile_semantics(program)
    _, births, ends, reads, _, _ = ea.extract_liveness_and_cliques(program)
    print(label, {
        name: sum(ea.addr_cost(layout[source]) for op in program.ops if op.code == name
                  for source in op.srcs)
        for name in ('mul', 'add', 'copy')
    }, 'exit', sum(ea.addr_cost(layout[v]) for v in program.outputs))
    for op in program.ops:
        v = op.dest
        if op.code == 'copy' and semantics[v] in (('A', 1, 3), ('A', 2, 3)):
            print(v, semantics[v], 'addr', layout[v], 'live', (births[v], ends[v]), 'reads', reads[v])


def main():
    seed = (WORK/'sixfork_actual.ir').read_text()
    trace, old = ea.parse_ir_to_ssa(seed)
    move = ('block', (120, 121, 122), 93)
    order = next(order for desc, order in orders(trace, 118, 119, 114, 129) if desc == move)
    merged = rewrite(trace, 118, 119, 93, 7, order)
    assert merged is not None
    assert ea.verify_and_score_ir(seed) == 665
    selected = (WORK/'slot_first.ir').read_text()
    proposal, new = ea.parse_ir_to_ssa(selected)
    assert proposal == merged
    assert ea.verify_and_score_ir(selected) == 665
    print('released slot audit', audit(trace, old, proposal, new, 118, 119))
    assert audit(trace, old, proposal, new, 118, 119) == (
        5, (87, 89, 88, 135), (92, 134), (86, 87, 88), [(118, 11, 87, 89)]
    )
    for tiers in (7, 8):
        assignment, score, optimal = ea.solve_tier_exact(merged, cutoff=667, max_tier=tiers)
        assert assignment and score == 665 and optimal
        print('exact fixed-trace score', score, 'tiers', tiers)
    summarize('seed', trace, old)
    summarize('proposal', proposal, new)


if __name__ == '__main__':
    main()
