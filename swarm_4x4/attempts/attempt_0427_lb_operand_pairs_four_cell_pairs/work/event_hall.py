"""Match independent output demands to fixed-stage exact product events."""
from collections import deque

from probe import ANCHORS, insert, json, make_basis, stages, targets, wedge


def parity(a, b):
    return (a & b).bit_count() % 2


def generators(x, y):
    """Affine pair with one common unknown cancellation direction."""
    formal = 1 << 32
    a, b = x & (formal - 1), y & (formal - 1)
    yield wedge(a, b)
    partner = (b if x & formal else 0) ^ (a if y & formal else 0)
    for i in range(32):
        if partner and partner != 1 << i:
            yield wedge(1 << i, partner)


def options(mem, tier, signature):
    keys = sorted(mem)
    for i, a in enumerate(keys):
        for b in keys[i+1:]:
            price = (a > tier) + (b > tier)
            if signature is None or signature == price:
                yield mem[a], mem[b]


def reduce(basis, value):
    for pivot, row in basis:
        if value >> (pivot - 1) & 1:
            value ^= row
    return value


def duals(kept, outputs):
    """Construct dual pivot rows for the quotient by the kept events."""
    basis = list(sorted(make_basis(kept).items(), reverse=True))
    kept_pivots = {p for p, _ in basis}
    reduced = [reduce(basis, q) for q in outputs]
    target_basis = make_basis(reduced)
    pivots = sorted(target_basis)
    functionals = []
    for p in pivots:
        dual = sum(((reduce(basis, 1 << i) >> (p - 1)) & 1) << i
                   for i in range(496))
        functionals.append(dual)
    assert len(make_basis(sum(parity(q, f) << j for j, f in enumerate(functionals))
                          for q in outputs)) == len(functionals)
    assert all(p not in kept_pivots for p in pivots)
    return functionals


def match(edges):
    """Return a matching and a Hall cut verified from alternating reachability."""
    owner = {}

    def extend(left, seen):
        for event in edges[left]:
            if event in seen:
                continue
            seen.add(event)
            if event not in owner or extend(owner[event], seen):
                owner[event] = left
                return True
        return False

    unmatched = [left for left in range(len(edges)) if not extend(left, set())]
    reachable = set(unmatched)
    pending = deque(unmatched)
    event_neighbors = set()
    while pending:
        for event in edges[pending.popleft()]:
            event_neighbors.add(event)
            assert event in owner
            left = owner[event]
            if left not in reachable:
                reachable.add(left)
                pending.append(left)
    assert len(reachable) - len(event_neighbors) == len(unmatched)
    assert set().union(*(edges[i] for i in reachable)) == event_neighbors
    return len(owner), sorted(reachable), sorted(event_neighbors)


def fixed_event_graph(data, tier, cutoff, outputs, retime=False):
    cancel = data.get("masks", [1 << 32])
    history = list(stages(data, cancel))
    grouped = []
    for stage, a, b in data["products"]:
        price = (a > tier) + (b > tier)
        memories = history if retime else [history[stage]]
        group = make_basis(g for mem in memories for x, y in options(mem, tier, price)
                           for g in generators(x, y))
        grouped.append((price, tuple(group.values())))
    kept = [v for price, group in grouped if price <= cutoff for v in group]
    fs = duals(kept, outputs)
    assert all(not parity(v, f) for f in fs for v in kept)
    edges = [{i for i, (price, group) in enumerate(grouped)
              if price > cutoff and any(parity(v, f) for v in group)}
             for f in fs]
    m, left, neighbors = match(edges)
    return dict(rank=len(fs), outside=sum(price > cutoff for price, _ in grouped),
                matching=m, hall_left=left, hall_right=neighbors)


if __name__ == "__main__":
    certificate = {}
    for file in sorted(ANCHORS.glob("anchor-*.json")):
        data = json.loads(file.read_text())
        for retime in (False, True):
            for tier in (4, 9):
                for cutoff in (0, 1):
                    key = f"{file.stem} retime={retime} tier={tier} cutoff={cutoff}"
                    result = fixed_event_graph(data, tier, cutoff, targets(), retime)
                    print(key, result["rank"], result["outside"], result["matching"])
                    certificate[key] = result
    from pathlib import Path
    Path(__file__).with_name("event_hall.json").write_text(json.dumps(certificate, indent=2) + "\n")
