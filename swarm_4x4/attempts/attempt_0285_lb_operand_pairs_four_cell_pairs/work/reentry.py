"""Re-entry episode replay for fixed linear-stage memories."""
from collections import defaultdict
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
ANCHORS = next(ROOT.glob("attempts/attempt_0227_*/work"))
TIERS = (4, 9)


def replay(ops):
    mem = {a: 1 << (a - 1) for a in range(1, 33)}
    states = [mem.copy()]
    for op, dst, *src in ops:
        if op == "cancel":
            value = 1 << (32 + src[0])
        else:
            value = mem[src[0]]
            if op == "add":
                value ^= mem[src[1]]
        mem[dst] = value
        states.append(mem.copy())
    return states


def episodes(states, tier):
    """Map stage/direction to a prior loss and its first subsequent restoration."""
    active = {v for a, v in states[0].items() if a <= tier}
    pending = {}
    history = {}
    restored = {}
    for stage, mem in enumerate(states):
        resident = {v for a, v in mem.items() if a <= tier}
        for value in active - resident:
            pending[value] = stage
        for value in resident - active:
            if value in pending:
                restored[value, pending[value]] = stage
        history[stage] = pending.copy()
        active = resident
    return history, restored


def charges(states, products, tier):
    pending, restored = episodes(states, tier)
    payments = {}
    for stage, a, b in sorted(products):
        for addr in (a, b):
            value = states[stage][addr]
            if value in pending[stage]:
                loss = pending[stage][value]
                arrival = restored.get((value, loss), stage + 1)
                assert arrival <= stage or addr > tier
                payments.setdefault((value, loss), min(arrival, stage))
    return payments


if __name__ == "__main__":
    for path in sorted(ANCHORS.glob("anchor-*.json")):
        data = json.loads(path.read_text())
        states = replay(data["ops"])
        print(path.stem, *(len(charges(states, data["products"], tier)) for tier in TIERS))
    states = replay([["copy", 33, 1], ["copy", 1, 5], ["copy", 1, 33],
                     ["copy", 33, 6], ["copy", 1, 7]])
    assert charges(states, [(2, 33, 8), (3, 1, 8), (4, 1, 8)], 4) == {(1, 2): 2}
    assert charges(states, [(3, 1, 8)], 4) == {(1, 2): 3}
    # One present cheap copy survives the first write. A later eviction opens a new episode.
    states = replay([["copy", 33, 1], ["copy", 2, 1], ["copy", 1, 5],
                     ["copy", 2, 6], ["copy", 2, 33], ["copy", 2, 7]])
    assert charges(states, [(3, 2, 8), (4, 33, 8), (6, 33, 8)], 4) == {(1, 4): 4, (1, 6): 6}
    # A restoration followed by eviction before any demand leaves its episode
    # uncharged. The demand belongs to the later loss.
    states = replay([["copy", 33, 1], ["copy", 1, 5],
                     ["copy", 1, 33], ["copy", 1, 6]])
    assert charges(states, [(4, 33, 8)], 4) == {(1, 4): 4}
