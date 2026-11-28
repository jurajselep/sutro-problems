"""Count compulsory slow product destinations before the next linear import."""
from collections import defaultdict
from functools import cache
from pathlib import Path
import json

from window_rank import rank


def inspect(data):
    products = defaultdict(list)
    for stage, *src in data["products"]:
        products[stage].append(src)
    memory = {a: 1 << (a - 1) for a in range(1, 33)}
    stages = []
    for t, (op, dst, *src) in enumerate([*data["ops"], ("end", 0)]):
        stages.append([[memory[a] for a in edge if a <= 4] for edge in products[t]])
        if op == "end":
            break
        barrier = op == "cancel" or (dst <= 4 and any(a > 4 for a in src))
        if op == "cancel":
            mask = data.get("cancel_masks")
            memory[dst] = (1 << (32 + src[0])) if mask is None else mask[src[0]]
        else:
            values = [memory[a] for a in src]
            memory[dst] = values[0] if op == "copy" else values[0] ^ values[1]
        stages.append(barrier)

    def minimum(cross_stages):
        later = set()
        forced = {}
        for t in reversed(range(len(stages))):
            stage = stages[t]
            if isinstance(stage, bool):
                if stage or not cross_stages:
                    later.clear()
                continue

            @cache
            def combined(mask):
                if not mask:
                    return frozenset(later)
                low = mask & -mask
                return combined(mask ^ low).union(stage[low.bit_length()-1])

            @cache
            def place(mask):
                if not mask:
                    return 0
                remainders = [mask ^ (1 << i) for i in range(len(stage)) if mask & (1 << i)]
                return min(int(rank(combined(r)) >= 4) + place(r) for r in remainders)

            full = (1 << len(stage)) - 1
            assert rank(combined(full)) <= 4
            spent = place(full)
            if spent:
                forced[t//2] = spent
            later.update(combined(full))
        return dict(minimum=sum(forced.values()), by_stage=dict(sorted(forced.items())))

    return dict(same_stage=minimum(False), import_free=minimum(True), raw_q4_budget=data["row"][5])


if __name__ == "__main__":
    result = {}
    for path in sorted(Path("../..").glob("attempts/attempt_0227*/work/anchor-*.json")):
        result[path.stem] = inspect(json.loads(path.read_text()))
        print(path.stem, result[path.stem])
    Path("work/anchor_rank.json").write_text(json.dumps(result, indent=2) + "\n")
