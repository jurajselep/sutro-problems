from itertools import combinations
from pathlib import Path

trace = Path(__file__).resolve().parents[1] / "candidate" / "best_4x4.ir"
lines = trace.read_text().splitlines()
inputs = list(map(int, lines[0].split(",")))
outputs = set(map(int, lines[-1].split(",")))
ops = [(op, *map(int, args.split(","))) for op, args in map(str.split, lines[1:-1])]
memory = {address: ({i}, set()) for i, address in enumerate(inputs)}
reads = []
last_write = {}
for pc, (op, dst, *srcs) in enumerate(ops):
    for src in srcs:
        reads.append((pc, src, bool(memory[src][1]), last_write.get(src)))
    terms = [memory[src] for src in srcs]
    if op == "mul":
        a, b = (term[0] for term in terms)
        products = set()
        for i in a:
            for j in b:
                if i != j:
                    products ^= {tuple(sorted((i, j)))}
        memory[dst] = (set(), products)
    elif op in {"add", "sub"}:
        memory[dst] = tuple(x ^ y for x, y in zip(*terms))
    else:
        assert op == "copy"
        memory[dst] = terms[0]
    last_write[dst] = pc

def counts(lo, hi):
    linear, quadratic, entry_linear, entry_quadratic = (0, 0, 0, 0)
    original = set()
    for pc, src, q, writer in reads:
        if not lo <= pc < hi or src <= 4:
            continue
        linear += not q
        quadratic += q
        if writer is None:
            assert not q
            original.add(src)
        elif writer < lo:
            entry_linear += not q
            entry_quadratic += q
    return linear, quadratic, entry_linear + len(original), entry_quadratic

ranked = []
extra_credits = 0
permanent = sorted(last_write[a] for a in outputs)
for lo, hi in combinations(permanent, 2):
    segments = [counts(0, lo), counts(lo, hi), counts(hi, len(ops))]
    totals = [sum(col) for col in zip(*segments)]
    assert totals[:2] == list(counts(0, len(ops))[:2])
    ranked.append((sum(totals[:2])-sum(totals[2:]), permanent.index(lo)+1,
                   permanent.index(hi)+1, totals))
    boundary = [writer for pc, src, q, writer in reads if pc == hi and src > 4 and q]
    extra_credits += bool(boundary) and all(writer is not None and writer >= lo for writer in boundary)
print("pairs", len(ranked), "best saving", max(ranked), "newly creditable", extra_credits)
print("cuts (3, 11)", next(row for row in ranked if row[1:3] == (3, 11)))
