"""Treat each product as needing a destination as well as its operand intervals."""
from collections import defaultdict
from functools import lru_cache
import json
from pathlib import Path

SLOTS = (1, 2, 3, 4)


def inspect(path):
    data = json.loads(path.read_text())
    ops = data['ops']
    stages = defaultdict(list)
    for stage, *src in data['products']:
        stages[stage].append(src)

    state = {a: 1 << (a - 1) for a in range(1, 33)}
    snapshots = [state.copy()]
    for kind, dst, *src in ops:
        if kind == 'cancel':
            value = 1 << (32 + src[0])
        elif kind == 'copy':
            value = state[src[0]]
        elif kind == 'add':
            value = state[src[0]] ^ state[src[1]]
        else:
            raise ValueError(kind)
        state[dst] = value
        snapshots.append(state.copy())

    def sweep(include_linear):
        later = set()
        min_total = 0
        by_stage = {}
        for stage in reversed(range(len(snapshots))):
            state = snapshots[stage]
            if include_linear and stage < len(ops) and ops[stage][0] != 'cancel':
                later.update(state[a] for a in ops[stage][2:] if a in SLOTS)
            four = {state[a] for a in SLOTS}
            assert len(four) == 4
            demands = [{state[a] for a in src if a in SLOTS} for src in stages[stage]]
            live = later & four
            masks = [sum(1 << i for i, a in enumerate(SLOTS) if state[a] in use)
                     for use in demands]
            baseline = sum(1 << i for i, a in enumerate(SLOTS) if state[a] in live)

            @lru_cache(None)
            def demand_union(remaining):
                if not remaining:
                    return baseline
                bit = remaining & -remaining
                return demand_union(remaining ^ bit) | masks[bit.bit_length() - 1]

            @lru_cache(None)
            def minimum(remaining):
                if not remaining:
                    return 0
                choices = [remaining ^ (1 << i) for i in range(len(masks))
                           if remaining & (1 << i)]
                return min((demand_union(tail) == 15) + minimum(tail) for tail in choices)

            charge = minimum((1 << len(masks)) - 1)
            if charge:
                by_stage[stage] = charge
            min_total += charge
            later.update(set().union(*demands))
        return min_total, by_stage

    print(path.stem, 'q4', data['row'][5], 'products only', sweep(False),
          'including fixed linear reads', sweep(True))


if __name__ == '__main__':
    for path in sorted(Path('../..').glob('attempts/attempt_0227*/work/anchor-*.json')):
        inspect(path)
