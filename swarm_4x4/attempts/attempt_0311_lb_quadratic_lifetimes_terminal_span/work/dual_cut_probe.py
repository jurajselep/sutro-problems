"""Replay one discarded product on both branches of the same cap-448 projection."""
import sys
from pathlib import Path

sys.dont_write_bytecode = True
WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parent.parent
sys.path.insert(0, str(next(ATTEMPTS.glob('attempt_0159_*/work'))))
from trace_ports import build, rank_mod


def audit(name, lines, expected, original_address=60, homes_pair=(1, 4), cut_override=None):
    path = WORK / (name + '.ir')
    path.write_text('\n'.join(lines) + '\n')
    cost, states, args, kinds, dst, quad, outs, linear = build(path, with_linear=True)
    homes = list(map(int, lines[0].split(',')))
    i, j = sorted(homes.index(a) for a in homes_pair)
    mask = 1 << (32 * i + j)
    end = len(args) + 1
    events = [(t, slot, a, v) for t, reads in args.items()
              for slot, (v, a) in enumerate(reads)]
    events += [(end, slot, dst[v], v) for slot, v in enumerate(outs)]
    full_rank_cuts = [t for t in range(end) if rank_mod([], [
        linear[v] for s, _, _, v in events if t < s < end and not quad[v]]) == 32]
    cut = full_rank_cuts[-1] if cut_override is None else cut_override
    assert cut in full_rank_cuts
    assert dst[1] == original_address and quad[1] == mask and 1 not in states[cut].values()
    assert {v for v in states[1].values() if quad[v] & mask} == {1}
    assert not any(quad[t] & mask for t in range(2, cut + 1) if kinds[t] == 'mul')
    out, = [v for v in outs if quad[v] & mask]
    # Backward parity identifies the actual origins reaching this output.
    def origins(boundary):
        pending = {out}
        for t in range(len(args), boundary, -1):
            if t in pending and kinds[t] != 'mul':
                pending.remove(t)
                for v, _ in args[t]:
                    pending.symmetric_difference_update([v])
        return {v for v in pending if quad[v] & mask}

    sources = origins(cut)
    carried = {v for v in sources if v <= cut}
    fresh = sources - carried
    branch = 'retention' if len(carried) % 2 else 'recomputation'
    assert branch == expected and (1 in origins(0)) == (branch == 'retention')
    live = {v for t, _, a, v in events if t > cut and states[cut].get(a) == v}
    width = rank_mod([quad[t] << 32 for t in kinds if t > cut and kinds[t] == 'mul'],
                     [quad[v] << 32 | linear[v] for v in live])
    assert width >= 35
    cut_charges = {next(e for e in events if e[0] > cut and e[3] == v) for v in live}
    # In both branches the discarded product itself has two actual operand reads.
    # Retention charges the read crossing the overwrite; recomputation charges
    # the two operand slots of a fresh product and its later use.
    charged = {e for e in events if e[0] == 1}
    if branch == 'retention':
        seed_parity = {v: v == 1 for v in quad if v <= 1}
        for t in range(2, cut + 1):
            seed_parity[t] = kinds[t] != 'mul' and sum(seed_parity[v] for v, _ in args[t]) % 2
        assert all(seed_parity[v] for v in carried)
        for carrier in carried:
            charged.add(next(e for e in events if e[0] > cut and e[3] == carrier))
            while carrier != 1:
                relay, = [e for e in events if e[0] == carrier and seed_parity[e[3]]]
                charged.add(relay)
                carrier = relay[3]
    else:
        produced = min(fresh)
        charged.update(e for e in events if e[0] == produced)
        charged.add(next(e for e in events if e[3] == produced))
    # Count the union by occurrence; a fresh producer's operand slot may
    # already be a crossing read and must then be charged only once.
    floors, layout_floors = {}, {}
    for threshold in (4, 16, 25):
        disjoint = {e for e in charged - cut_charges if e[2] > threshold}
        floors[threshold] = width - threshold + len(disjoint)
        layout_floors[threshold] = sum(e[2] > threshold for e in cut_charges) + len(disjoint)
        assert floors[threshold] <= layout_floors[threshold] <= sum(e[2] > threshold for e in events)
    q4 = sum(4 < e[2] and e[0] < end and bool(quad[e[3]]) for e in charged)
    rows_file = next(ATTEMPTS.glob('attempt_0250_*/work/minimum-rows.log'))
    rows = [tuple(map(int, line.split())) for line in rows_file.read_text().splitlines()[4:]]
    assert len(rows) == 21 and all(row[11:13] == (20, 10) for row in rows)
    keep = [i for i, row in enumerate(rows, 1)
            if row[11] >= floors[16] and row[12] >= floors[25] and row[5] >= q4]
    print(f'{name}: cost={cost} cut={cut} last_full_cut={full_rank_cuts[-1]} width={width} retained={sorted(carried)} fresh={sorted(fresh)}')
    print(f'  charged={sorted(charged)} overlap={sorted(charged & cut_charges)}')
    print(f'  width-only floors={floors} Q4>={q4} survivors={len(keep)}/21 rows={keep}')
    print(f'  layout floors={layout_floors}')


if __name__ == '__main__':
    header, *ops = (WORK.parent / 'candidate/best_4x4.ir').read_text().splitlines()
    producer = ops.index('mul 16,1,4')
    for scratch in (15, 60):
        audit(f'retained_prefix_relay_{scratch}', [header, f'mul {scratch},1,4',
              f'copy 16,{scratch}', f'copy {scratch},3', *ops[:producer], *ops[producer+1:]],
              'retention', original_address=scratch)
    audit('recomputed_prefix_discard', [header, 'mul 60,4,1', 'copy 60,3', *ops], 'recomputation')
    audit('recomputed_staged_operand', [header, 'mul 60,4,1', 'copy 60,3',
          *ops[:producer], 'copy 61,4', 'mul 16,1,61', *ops[producer+1:]], 'recomputation')

    producer = ops.index('mul 5,1,7')
    for scratch in (15, 60):
        audit(f'matched_retention_{scratch}', [header, f'mul {scratch},5,7',
              f'copy 62,{scratch}', f'copy {scratch},3', *ops[:producer],
              'copy 5,62', *ops[producer+1:]], 'retention',
              original_address=scratch, homes_pair=(5, 7), cut_override=5)
    audit('matched_recomputation_cheap', [header, 'mul 60,5,7', 'copy 60,3', *ops],
          'recomputation', homes_pair=(5, 7))
    audit('matched_recomputation_fresh_operand', [header, 'mul 60,5,7', 'copy 60,3',
          *ops[:producer], 'copy 61,7', 'mul 5,1,61', *ops[producer+1:]],
          'recomputation', homes_pair=(5, 7))
    audit('matched_recomputation_two_medium_operands', [
        header, 'mul 60,5,7', 'copy 60,3', *ops[:producer],
        'copy 63,24', 'copy 64,25', 'copy 24,1', 'copy 25,7',
        'mul 5,24,25', 'copy 24,63', 'copy 25,64', *ops[producer+1:],
    ], 'recomputation', homes_pair=(5, 7))
    audit('matched_retention_two_medium_relays', [
        header, 'mul 25,5,7', 'copy 63,24', 'copy 24,25', 'copy 62,24',
        'copy 24,63', 'copy 25,3', *ops[:producer], 'copy 5,62', *ops[producer+1:],
    ], 'retention', original_address=25, homes_pair=(5, 7), cut_override=8)
