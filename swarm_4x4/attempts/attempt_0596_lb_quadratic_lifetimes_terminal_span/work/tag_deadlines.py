"""Replay latest input openings allowed by exact suffix output-tag spans."""

from collections import Counter
from functools import cache
import json
from math import prod
from pathlib import Path
import sys

ATTEMPTS = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0541_*/work"))))
from ir_replay import LINEAR, add, replay
from matmul.matmul import _parse


def in_span(basis, value):
    while value:
        pivot = value.bit_length() - 1
        if pivot not in basis:
            return False
        value ^= basis[pivot]
    return True


def required_outputs(coord):
    if coord < 16:
        return tuple(4 * (coord // 4) + j for j in range(4))
    return tuple(4 * i + (coord - 16) % 4 for i in range(4))


def count_orders(slots, deadlines):
    """Count labelings of distinct ingress slots, with strict deadlines."""
    limits = tuple(sorted(deadlines))
    packed = prod(sum(k < limit for k in slots) - j
                  for j, limit in enumerate(limits))

    @cache
    def enumerate_orders(used):
        j = used.bit_count()
        if j == len(slots):
            return 1
        return sum(enumerate_orders(used | (1 << i))
                   for i, deadline in enumerate(deadlines)
                   if not (used >> i & 1) and slots[j] < deadline)

    assert packed == enumerate_orders(0)
    return packed


def count_union_orders(slots, coords, suffix_ranks):
    """Allow any output space of the measured rank at each cut."""
    footprints = [sum(1 << o for o in required_outputs(u)) for u in coords]

    @cache
    def count(pending):
        if not pending:
            return 1
        k = slots[len(slots) - pending.bit_count()]
        needed = 0
        for i, footprint in enumerate(footprints):
            if pending >> i & 1:
                needed |= footprint
        if needed.bit_count() > suffix_ranks[k]:
            return 0
        return sum(count(pending ^ (1 << i)) for i in range(len(coords))
                   if pending >> i & 1)

    return count((1 << len(slots)) - 1)


def frontier():
    """Forget tag identities and test the union of all pending output directions."""
    source = next(ATTEMPTS.glob("attempt_0540_*/work/cut_probe.json"))
    for row in json.loads(source.read_text())["free"]:
        witness = row["witness"]
        counts = Counter(required_outputs(u) for u in witness["unopened"])
        groups = list(counts)
        attainable = [0] * 17
        for mask in range(1 << len(groups)):
            outputs = set()
            pending = 0
            for i, group in enumerate(groups):
                if mask >> i & 1:
                    outputs.update(group)
                    pending += counts[group]
            attainable[len(outputs)] = max(attainable[len(outputs)], pending)
        size = len(witness["unopened"])
        floors = [(slots, size - max(attainable[:slots + 1]))
                  for slots in (16, 15, 12, 8, 4, 3)]
        print(f"cap-448 profile={row['profile']} U={size} "
              f"(suffix slots, minimum openings since cut)={floors}")


def probe(path):
    score, states, ops, _ = replay(path)
    inputs, _, outputs = _parse(path.read_text())
    originals = dict(zip(inputs, range(32), strict=True))
    reads = [[] for _ in inputs]
    for k, (_, dst, src) in enumerate(ops):
        for addr in src:
            if addr in originals:
                reads[originals[addr]].append(k)
        originals.pop(dst, None)
    assert all(reads)

    observe = {addr: 1 << o for o, addr in enumerate(outputs)}
    tags, linear_basis = {}, {}
    critical = None
    for k in reversed(range(len(ops))):
        op, dst, src = ops[k]
        tag = observe.pop(dst, 0)
        args = [states[k][addr] for addr in src]
        if op == "mul":
            if tag and all(args):
                assert max(args) <= LINEAR
                tags[k] = tag
        else:
            for addr in src:
                observe[addr] = observe.get(addr, 0) ^ tag
        for arg in args:
            if arg <= LINEAR:
                add(linear_basis, arg)
        if critical is None and len(linear_basis) == 32:
            critical = k
    assert critical is not None

    # Independently verify the contraction tensor from the extracted backward tags.
    contraction = Counter()
    for k, tag in tags.items():
        a, b = (states[k][addr] for addr in ops[k][2])
        for u in range(32):
            partner = (b if a >> u & 1 else 0) ^ (a if b >> u & 1 else 0)
            while partner:
                bit = partner & -partner
                partner ^= bit
                contraction[u, bit.bit_length() - 1] ^= tag
    for u in range(32):
        partners = (range(16 + 4 * (u % 4), 20 + 4 * (u % 4))
                    if u < 16 else range((u - 16) // 4, 16, 4))
        expected = dict(zip(partners, (1 << o for o in required_outputs(u)), strict=True))
        assert all(contraction[u, v] == expected.get(v, 0) for v in range(32))

    ordered = sorted(tags, reverse=True)
    count_deadline = ordered[3]
    basis, deadline = {}, {}
    rank_deadline = None
    suffix_ranks = {}
    for k in reversed(range(len(ops))):
        add(basis, tags.get(k, 0))
        suffix_ranks[k] = len(basis)
        if k not in tags:
            continue
        if len(basis) == 4 and rank_deadline is None:
            rank_deadline = k
        for u in range(32):
            if u not in deadline and all(in_span(basis, 1 << o)
                                         for o in required_outputs(u)):
                deadline[u] = k
    for u, occurrences in enumerate(reads):
        assert occurrences[0] <= deadline[u] <= rank_deadline <= count_deadline
        if len(occurrences) == 1:
            assert ops[occurrences[0]][0] != "mul"
            assert occurrences[0] < deadline[u]

    unopened = [u for u in range(32) if reads[u][0] >= critical]
    one_shot = [u for u in unopened if inputs[u] > 25 and len(reads[u]) == 1]
    gains = [count_deadline - deadline[u] for u in unopened]
    print(f"score={score} cut={critical} unopened={len(unopened)} "
          f"earlier={sum(delta > 0 for delta in gains)} count_deadline={count_deadline} "
          f"max_advance={max(gains, default=0)} one_shot={len(one_shot)}")
    print("  (input index, actual, tag deadline) for unopened high one-shot:",
          [(u, reads[u][0], deadline[u]) for u in one_shot])
    if one_shot:
        slots = sorted(reads[u][0] for u in one_shot)
        assert len(set(slots)) == len(slots)
        count_orders_only = count_orders(slots, [count_deadline] * len(slots))
        rank_orders = count_orders(slots, [rank_deadline] * len(slots))
        union_orders = count_union_orders(slots, one_shot, suffix_ranks)
        tag_orders = count_orders(slots, [deadline[u] for u in one_shot])
        assert 1 <= tag_orders <= union_orders <= rank_orders <= count_orders_only
        print(f"  fixed ingress slots: count-only={count_orders_only} "
              f"rank-only={rank_orders} joint-union={union_orders} exact-tags={tag_orders}")
    for k in sorted({deadline[u] for u in one_shot}):
        due = sum(deadline[u] <= k for u in one_shot)
        slots = sum(op != "mul" for op, _, _ in ops[critical:k])
        assert due <= slots
        print(f"  before {k}: tag jobs={due} ingress slots={slots}")


if __name__ == "__main__":
    for arg in sys.argv[1:]:
        if arg == "--frontier":
            frontier()
        else:
            probe(Path(arg))
