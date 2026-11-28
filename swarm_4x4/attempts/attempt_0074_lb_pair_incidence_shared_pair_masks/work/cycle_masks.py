from collections import Counter

CHARACTERS = tuple(range(1, 16))
MASK = [sum(((tag & f).bit_count() % 2) << (f - 1) for f in CHARACTERS)
        for tag in range(16)]
ALL = (1 << 15) - 1

def canonical_cycles(max_edges):
    # Normalize independent tags in first-occurrence order. A prefix keeps,
    # character by character, its initial run and its open trailing run.
    def walk(tags, dimension, first, pending, odd, even):
        n = len(tags)
        if n >= 3 and tags[-1] != tags[0] and not pending:
            # At the seam, an open suffix combines with the initial prefix.
            # First-run parity is tracked separately from interior runs.
            if not ((odd & first) | (even & (ALL ^ first))):
                yield tags, dimension
        if n == max_edges:
            return
        for tag in range(1, min(16, (1 << dimension) + 1)):
            if tags and tag == tags[-1]:
                continue
            active = MASK[tag]
            # The first run may close with either parity, since the cyclic
            # suffix could join it. All other completed runs must be odd.
            if even & ~active:
                continue
            closes = pending & ~active
            first_odd = first ^ closes if n % 2 else first
            new_odd = active & ~(pending | odd)
            new_even = active & odd
            yield from walk(tags + (tag,), dimension + (tag == (1 << dimension)),
                            first_odd, pending & active, new_odd, new_even)
    yield from walk((), 0, 0, ALL, 0, 0)

def valid(tags):
    n = len(tags)
    for f in CHARACTERS:
        bits = [(tag & f).bit_count() % 2 for tag in tags]
        if all(bits):
            return False
        start = bits.index(0)
        run = 0
        for step in range(1, n + 1):
            if bits[(start + step) % n]:
                run += 1
            else:
                if run and not run % 2:
                    return False
                run = 0
    return True

if __name__ == '__main__':
    result = Counter()
    for tags, dimension in canonical_cycles(12):
        assert valid(tags), tags
        result[len(tags), dimension] += 1
    for n in range(3, 13):
        print(n, [result[n, d] for d in range(1, 5)])
