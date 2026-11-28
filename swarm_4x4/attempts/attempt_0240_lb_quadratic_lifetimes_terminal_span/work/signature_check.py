"""Check the two-head signature exclusion over all normalized 4-vector pairs."""
from itertools import product

def outer(left, right):
    return sum((right if left >> i & 1 else 0) << (4 * i) for i in range(4))

cases = 0
for v, w in product(range(1, 16), repeat=2):
    if v == w:
        continue
    residues = {}
    for b in range(1, 16):
        head = outer(v, b)
        assert head
        for residue in (outer(w, b), outer(v ^ w, b)):
            assert residue
            assert residues.setdefault(residue, head) == head
            cases += 1
assert cases == 6300
print(f'{cases} dependent nonzero signatures checked over 210 independent pairs')
