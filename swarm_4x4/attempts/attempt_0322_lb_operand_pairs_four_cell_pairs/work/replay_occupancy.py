"""Replay each solver witness against product-window occupancy."""
import json
from pathlib import Path


def replay(anchor_path, witness_path):
    anchor = json.loads(anchor_path.read_text())
    witness = {stage['stage']: stage for stage in json.loads(witness_path.read_text())}
    memory = {a: 1 << (a - 1) for a in range(1, 33)}
    states = [memory.copy()]
    linear_reads = []
    for op, dst, *sources in anchor['ops']:
        linear_reads.append({memory[a] for a in sources if a <= 4}
                            if op != 'cancel' else set())
        if op == 'cancel':
            value = 1 << (32 + sources[0])
        else:
            value = memory[sources[0]]
            if op == 'add':
                value ^= memory[sources[1]]
        memory[dst] = value
        states.append(memory.copy())
    owed = set()
    spill_stages = []
    bound = 0
    reads4, reads9, products = 0, 0, 0
    used = set()
    for stage in reversed(range(len(states))):
        if stage < len(linear_reads):
            owed.update(linear_reads[stage])
        if stage not in witness:
            continue
        placements = witness[stage]
        pairs = placements['pairs']
        cheap = {states[stage][address] for address in range(1, 5)}
        middle = {states[stage][address] for address in range(1, 10)}
        releasable = cheap - owed
        # Test each possible final resident to release. Schedule all of its
        # incident products first. Only the last can reuse its address.
        least = len(pairs)
        for v in releasable:
            incident = sum(v in pair for pair in pairs)
            least = min(least, max(0, incident - 1))
        charged = placements['billed_spills']
        assert least <= charged
        products += len(pairs)
        reads4 += sum(v not in cheap for pair in pairs for v in pair)
        reads9 += sum(v not in middle for pair in pairs for v in pair)
        used.update(v for pair in pairs for v in pair)
        if least:
            spill_stages.append((stage, least, len(cheap & owed)))
        bound += least
        owed.update(v for pair in pairs for v in pair if v in cheap)
    c, _, _, _, m4, _, _, expected_p, _, _, r9, *_ = anchor['row']
    assert products == expected_p
    assert reads4 == m4 and reads9 <= r9 + c - 31
    assert len(used) == anchor['distinct']
    print(witness_path.stem, 'products', products, 'slow ports', (reads4, reads9),
          'minimum across witness stages', bound, 'forced stages', spill_stages)


if __name__ == '__main__':
    for witness in sorted(Path('work').glob('anchor-*-occupancy-*.json')):
        anchor_id = witness.stem.split('-')[1]
        anchor, = Path('../..').glob(f'attempts/attempt_0227*/work/anchor-{anchor_id}.json')
        replay(anchor, witness)
