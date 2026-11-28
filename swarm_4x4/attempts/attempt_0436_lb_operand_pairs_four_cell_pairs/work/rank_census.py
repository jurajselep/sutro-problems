"""Exhaust all sets of selected character words in a four-tag basis."""
def rank(words):
    pivots = [0] * 4
    for word in words:
        while word:
            i = word.bit_length() - 1
            if not pivots[i]:
                pivots[i] = word
                break
            word ^= pivots[i]
    return sum(bool(p) for p in pivots)


def generated_span(words):
    span = {0}
    generators = []
    for word in reversed(words):
        if word not in span:
            generators.append(word)
            span |= {word ^ value for value in span}
    return generators, span


maxima = {}
for mask in range(1 << 15):
    words = [w for w in range(1, 16) if mask >> (w - 1) & 1]
    r = rank(words)
    generators, span = generated_span(words)
    assert len(generators) == r and set(words) <= span and len(span) == 1 << r
    excess = sum(max(w.bit_count() - 2, 0) for w in words)
    full = int(15 in words)
    assert excess <= min(2 * len(words), len(words) + full, 6, r + full + (r == 4))
    maxima[r, full] = max(maxima.get((r, full), 0), excess)
print(maxima)
