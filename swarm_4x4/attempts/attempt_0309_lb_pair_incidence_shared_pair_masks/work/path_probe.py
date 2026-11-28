"""Minimum binary nullity for exceptional even-edge paths by tag span."""
from collections import Counter
from clean_cycles import bits

def paths(n, budget, require_even_active=False):
    def walk(tags, dim, odd, even, cost, parity):
        if len(tags) == n:
            total = cost + even.bit_count()
            if total <= budget and (not require_even_active or parity == even):
                yield tags, dim, total
            return
        for t in range(1, (1 << dim) + (dim < 4)):
            if tags and t == tags[-1]:
                continue
            on = bits[t]
            new_cost = cost + (even & ~on).bit_count()
            if new_cost > budget:
                continue
            yield from walk(tags+(t,), dim+(t == 1 << dim),
                            on & ~odd, on & odd, new_cost, parity ^ (even & ~on))
    return walk((),0,0,0,0,0)

if __name__ == '__main__':
    for n in (2,4,6,8,10):
        hist, examples = Counter(), {}
        for tags, dim, cost in paths(n,2):
            hist[dim,cost]+=1
            examples.setdefault((dim,cost), tags)
        print(n, dict(hist), examples, flush=True)
