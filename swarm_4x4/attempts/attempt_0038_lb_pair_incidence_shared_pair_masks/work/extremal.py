"""Exact bounded enumeration of the scalar relaxation at cost <= 426."""
from itertools import product


def extremal_cases(cap):
    # All variables are nonnegative. The t0>=3P+32 constraint bounds P.
    for c in range(33):
        n0, n1 = max(0, 32-c), max(0, 31-c)
        for p in range((cap - 168) // 4 + 1):
            t_floor = max(n0 + 2*p + 64, n0 + 3*p + 32)
            available = cap - (n1 + p + 32 + 104)
            for n4 in range(max(0, 28-c), available - t_floor + 1):
                for m4 in range(available - t_floor - n4 + 1):
                    q4 = max(0, (98 - 3*n4 - m4) // 4)
                    t_min = max(t_floor, (537 + 5*c)//2 - m4 - 2*p)
                    for t0 in range(t_min, available - n4 - m4 - q4 + 1):
                        yield c, p, n4, m4, q4, t0, (t0+m4-2*p-28)//2


def main():
    cases = list(extremal_cases(425))
    assert len(cases) == 12
    print(' c  P n4 m4 q4  t0 Dmax projected_rank_min')
    for c, p, n4, m4, q4, t0, d in cases:
        assert c == 0 and d + 2*p == 120
        # Bad four-cycles add 2/3 each to the defect but improve the
        # projection loss by four per bad cycle missed by one character.
        paths = d - p
        projected_rank = min(d - (d - 2*paths - 4*bad)//3 - 2*bad
                             - 2*(d-32) + 4*((bad+4)//5)
                             for bad in range((d-2*paths)//4 + 1))
        assert projected_rank > 8
        print(c, p, n4, m4, q4, t0, d, projected_rank)
    # Apply the general saturation cut on the actual direction count.
    def surviving(cap):
        for case in extremal_cases(cap):
            c, p, *_, cap_d = case
            for d in range((483+5*c)//4-2*p, cap_d+1):
                if d + 2*p != 120 or p+d >= 84:
                    yield case, d

    assert not list(surviving(425))
    candidate = next(surviving(426))
    print('426 feasible in the scalar saturation-cut relaxation:', candidate)
    # Check the exact 4-cycle identity without quotienting by a basis change.
    valid = 0
    for tags in product(range(1, 16), repeat=4):
        if any(tags[i] == tags[(i+1)%4] for i in range(4)):
            continue
        if any(sum(((f & tag).bit_count() % 2) << i for i, tag in enumerate(tags))
               in (3, 6, 9, 12, 15) for f in range(1, 16)):
            continue
        a, b, c, d = tags
        assert (a == c and d == a ^ b) or (b == d and c == a ^ b)
        valid += 1
    assert valid == 420
    print('4-cycle tag patterns satisfying the binary rank condition:', valid)


if __name__ == '__main__':
    main()
