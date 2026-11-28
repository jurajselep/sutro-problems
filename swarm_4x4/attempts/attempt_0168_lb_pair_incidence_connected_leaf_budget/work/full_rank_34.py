"""One-character example with 34 failed degree-one endpoints and invertible compression."""
import json

n = 16
ones = (1 << n) - 1
columns = [1 << i for i in range(n)] + [ones]

def parity(x):
    return x.bit_count() % 2

def act(rows, x):
    return sum(parity(row & x) << i for i, row in enumerate(rows))

# Cross block of X M X^T, where M is 17 disjoint pairs and the physical
# columns are [I | ones] separately in the two 16-dimensional halves.
cross = [0] * n
for v in columns:
    for i in range(n):
        if (v >> i) & 1:
            cross[i] ^= v
assert all(act(cross, act(cross, 1 << i)) == 1 << i for i in range(n))
pairings = [parity(v & act(cross, v)) for v in columns]
assert pairings == [0] * 17

print(json.dumps(dict(active_vertices=34, physical_pairs=17, adjacency_rank=34,
                      compressed_rank=32, branching_excess=0, failed_endpoints=34,
                      inverse_pairings=pairings)))
