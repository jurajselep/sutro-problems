"""Enumerate GL(4,2) representatives of admissible character-labeled cycles."""
from collections import Counter
from itertools import product

def choices(basis):
    span = [0]
    for b in basis:
        span += [x ^ b for x in span]
    return span[1:] + ([1 << len(basis)] if len(basis) < 4 else [])

def admissible(tags, f):
    bits = [(f & t).bit_count() % 2 for t in tags]
    if all(bits):
        return False
    start = bits.index(0)
    run = 0
    for b in bits[start + 1:] + bits[:start + 1]:
        if b:
            run += 1
        elif run:
            if run % 2 == 0:
                return False
            run = 0
    return True

def normalized(n, seq=(), basis=()):
    if n == 0:
        if seq[0] != seq[-1] and all(admissible(seq, f) for f in range(1, 16)):
            yield seq
        return
    for t in choices(basis):
        if seq and seq[-1] == t:
            continue
        yield from normalized(n-1, seq+(t,), basis+(t,) if t == 1 << len(basis) else basis)

def mul(a,b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        a <<= 1
        if a & 16:
            a ^= 19
        b >>= 1
    return c

def prod(ts):
    result = 1
    for t in ts:
        result = mul(result, t)
    return result

def weight(t):
    return (9 if t&1 else 0) ^ (4 if t&2 else 0) ^ (2 if t&4 else 0) ^ (1 if t&8 else 0)

def embeddings(rank, basis=(), span=frozenset({0})):
    if len(basis) == rank:
        yield tuple(weight(t) for t in basis)
        return
    for t in range(1,16):
        if t not in span:
            yield from embeddings(rank, basis+(t,), span | {x^t for x in span})

for n in range(3,8):
    pats = list(normalized(n))
    print(n, len(pats), Counter(max(s).bit_length() for s in pats), pats[:25], flush=True)
    if n % 2:
        continue
    singular = Counter()
    for s in pats:
        for ws in embeddings(max(s).bit_length()):
            scale = [0]
            for w in ws:
                scale += [w^x for x in scale]
            if prod(scale[t] for t in s[::2]) == prod(scale[t] for t in s[1::2]):
                singular[sum(all(not (f&t).bit_count()%2 for t in s) for f in range(1,16))] += 1
    print('singular by inactive characters:', singular, flush=True)
