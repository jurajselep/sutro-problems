"""Exact product event Hall tests for short coordinate-cut families."""
import itertools
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
PREV = next(HERE.parent.parent.glob("attempt_0350_*/work"))

def binary_rank(vectors):
    basis = {}
    for value in vectors:
        while value:
            pivot = value.bit_length()
            if pivot not in basis:
                basis[pivot] = value
                break
            value ^= basis[pivot]
    return len(basis)

def wedge(pair):
    a,b=pair
    return sum((((b >> i & 1)*a ^ (a >> i & 1)*b) & ((1<<i)-1)) << (i*(i-1)//2)
               for i in range(32))

def pairs_by_cost(data, tier):
    mem = {a: 1 << (a - 1) for a in range(1, 33)}
    costs = {}
    for op, dst, *src in [*data["ops"], ("end", 0)]:
        cheapest = {}
        for address, value in sorted(mem.items(), reverse=True):
            if value:
                cheapest[value] = address
        for a, b in itertools.combinations(sorted(cheapest), 2):
            cost = int(cheapest[a]>tier) + int(cheapest[b]>tier)
            costs[a,b] = min(cost, costs.get((a,b), 2))
        if op == "copy":
            mem[dst] = mem[src[0]]
        elif op == "add":
            mem[dst] = mem[src[0]] ^ mem[src[1]]
        elif op == "cancel":
            mem[dst] = data["masks"][src[0]]
    return costs

def targets():
    return [sum(wedge((1<<(4*i+k),1<<(16+4*k+j))) for k in range(4))
            for i,j in itertools.product(range(4), repeat=2)]

def quotient(data, tier):
    costs = pairs_by_cost(data, tier)
    grouped = [[wedge(pair) for pair,c in costs.items() if c == price] for price in range(3)]
    cheap, cheap_and_single = grouped[0], grouped[0]+grouped[1]
    target = targets()
    quotients = [binary_rank(space + target) - binary_rank(space)
                 for space in (cheap, cheap_and_single)]
    return [len(g) for g in grouped], quotients

if __name__ == "__main__":
    anchors = next(HERE.parent.parent.glob("attempt_0227_*/work"))
    for path in [*sorted(anchors.glob("anchor-*.json")), PREV/"row-173-pair-OPTIMAL-0.json"]:
        data=json.loads(path.read_text())
        if any(op[0] == "cancel" for op in data["ops"]) and "masks" not in data:
            print(path.stem, "uninstantiated cancellation")
            continue
        for tier, budget in [(4,data["row"][4]), (9,data["row"][10]-31)]:
            count, req = quotient(data,tier)
            print(path.stem, tier, count, req, "deficit", sum(req)-budget)
