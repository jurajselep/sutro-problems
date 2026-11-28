from itertools import combinations, product

def dot(a, b):
    return (a & b).bit_count() % 2

for length in (1, 2):
    for tags in product(range(16), repeat=length):
        assert all(
            sum(dot(f, t) * any(dot(f, a) for a in tags) for f in range(16)) % 2 == 0
            for t in (1, 2, 4, 8)
        )

pairs = list(combinations(range(1, 16), 2))
assert all(any(dot(a, t) != dot(b, t) for t in (1, 2, 4, 8)) for a, b in pairs)
print(f"272 short stars pass all four cuts. All {len(pairs)} distinct near pairs violate a cut.")

max_visits = 0
for t in range(1, 16):
    cut = [f for f in range(1, 16) if not dot(f, t)]
    assert len(cut) == 7
    assert all(sum(dot(f, a) for f in cut) <= 4 for a in range(16))
    for a, b in product(range(16), repeat=2):
        visits = sum(bool(dot(f, a) or dot(f, b)) for f in cut)
        max_visits = max(max_visits, visits)
assert max_visits == 6
print("All 3,840 hyperplane two-tag checks give at most six visits.")
