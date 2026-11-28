"""Cycle words and the weighted determinant over GF(16), modulo change of tag basis."""
from collections import Counter
from functools import lru_cache
from clean_cycles import census

def multiply(x, y):
    a = 0
    for _ in range(4):
        if y & 1:
            a ^= x
        y >>= 1
        x <<= 1
        if x & 16:
            x ^= 19
    return a

mul = tuple(tuple(multiply(x,y) for y in range(16)) for x in range(16))
def substitutions(dim, span=(0,)):
    if dim == 0:
        yield span
    else:
        for t in range(1,16):
            if t not in span:
                yield from substitutions(dim-1, span+tuple(t^s for s in span))

def even_determinant(tags, weights):
    left = right = 1
    for i in range(0,len(tags),2):
        left = mul[left][weights[tags[i]]]
        right = mul[right][weights[tags[i+1]]]
    return left ^ right

def main():
    for n in (8,10,12):
        count, witness = Counter(), {}
        for dim, tags in census(n, words=True):
            if dim < 4:
                continue
            for weights in substitutions(dim):
                if weights[1] != 1:
                    # Scalar multiplication preserves the determinant's vanishing.
                    continue
                if even_determinant(tags,weights) == 0:
                    count[dim] += 1
                    witness.setdefault(dim, (tags, weights))
        print(n, dict(count), witness, flush=True)

if __name__ == '__main__':
    main()
