"""Exhaust the retiring panel's legal orders with a fixed next-row handoff."""
import random
from panel531 import identity, deps, products, scan

def topological(lo, hi, terminal):
    internal = set(range(lo,hi))
    peers = set(products) & internal
    def visit(todo, prefix):
        if not todo:
            yield identity[:lo] + prefix + identity[hi:]
        for i in sorted(todo):
            if deps[i] & todo or (i == terminal and ((peers - {i}) & todo)):
                continue
            yield from visit(todo-{i}, prefix+(i,))
    yield from visit(internal, ())

def trials():
    pool = []
    for lo, hi, terminal in ((15, 19, 16), (44, 50, 47), (76, 82, 78)):
        # The new inner-index panel's first multiplication, outside the
        # patch, uses the same output lane as the retiring panel's last.
        next_product = min(i for i in products if i >= hi)
        assert products[terminal][:2] == products[next_product][:2]
        for order in topological(lo, hi, terminal):
            pool.append(((lo, hi, terminal, order[lo:hi]), order))
    random.Random(531).shuffle(pool)
    return pool

if __name__ == "__main__":
    scan("tailturn", trials(), 1)
