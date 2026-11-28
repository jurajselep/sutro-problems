"""Independent edge-order DP for near-complete 4x4 panels."""
from itertools import combinations

edge_vertices = tuple((1 << (i // 4)) | (1 << (4 + i % 4)) for i in range(16))
full = (1 << 16) - 1
used_vertices = [0] * (full + 1)
for mask in range(1, full + 1):
    lsb = mask & -mask
    used_vertices[mask] = used_vertices[mask ^ lsb] | edge_vertices[lsb.bit_length()-1]

def order(panel):
    """Place the next edge if every spanning live interval and both ends fit."""
    predecessor = {0: None}
    stack = [0]
    while stack:
        seen = stack.pop()
        if seen == panel:
            witness = []
            while seen:
                old = predecessor[seen]
                witness.append((old ^ seen).bit_length()-1)
                seen = old
            return witness[::-1]
        remaining = panel ^ seen
        spanning = used_vertices[seen] & used_vertices[remaining]
        options = remaining
        while options:
            edge = options & -options
            options ^= edge
            nxt = seen | edge
            if nxt in predecessor or (spanning | edge_vertices[edge.bit_length()-1]).bit_count() > 4:
                continue
            predecessor[nxt] = seen
            stack.append(nxt)
    return None

for n in range(3):
    panels = [full ^ sum(1 << e for e in gone) for gone in combinations(range(16), n)]
    witnesses = [s for panel in panels if (s := order(panel)) is not None]
    print('missing', n, 'orders found',len(witnesses),'panels',len(panels))
    assert not witnesses
witness = order(0x1fff)
print('13-edge witness', witness)
assert witness is not None
