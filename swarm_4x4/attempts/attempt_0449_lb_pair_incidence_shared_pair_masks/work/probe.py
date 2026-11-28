"""Independent enumeration of the local charge and the hub equality data."""
from itertools import combinations_with_replacement

F = range(1, 16)
INV = [0, 1, 9, 14, 13, 11, 7, 6, 15, 2, 12, 5, 10, 4, 3, 8]


def bit(f, t):
    return (f & t).bit_count() % 2


def profile(tags):
    selected = [sum(bit(f, t) for t in tags) for f in F]
    return (sum(x > 0 for x in selected),
            sum(max(0, x - 2) for x in selected),
            sum(x >= 3 for x in selected))


if __name__ == "__main__":
    for t in F:
        assert min(sum(bit(f, t) and not bit(INV[f], q) for f in F)
                   for q in range(16)) == 2

    for d, expected_score in [(3, 30), (4, 36), (5, 44)]:
        score = 0
        equality_profiles = set()
        for tags in combinations_with_replacement(range(16), d):
            v, c, b = profile(tags)
            val = 2 * v + c
            if val > score:
                score = val
                equality_profiles.clear()
            if val == score:
                equality_profiles.add((v, c, b))
            if d == 4 and v == 15:
                for t in tags:
                    through = [f for f in F if bit(f, t) and sum(bit(f, u) for u in tags) >= 3]
                    assert len(through) == 4
                    assert [u for u in F if all(bit(f, u) for f in through)] == [t]
        assert score == expected_score
        if d == 4:
            assert equality_profiles == {(12, 12, 8), (14, 8, 6), (15, 6, 5)}
        print(d, score, sorted(equality_profiles))
