"""Disjoint product blocks and mod-two operand import certificates."""
from pathlib import Path
from collections import defaultdict
import json

def rank(vectors):
    basis = {}
    for v in vectors:
        while v:
            i = v.bit_length()
            if i not in basis:
                basis[i] = v
                break
            v ^= basis[i]
    return len(basis)

def probe(path):
    lines = path.read_text().splitlines()
    mem = {int(a): 1 << i for i, a in enumerate(lines[0].split(","))}
    products, states, slow = [], [], []
    for line in lines[1:]:
        fields = line.split()
        if len(fields) != 2:
            continue
        op, args = fields
        d, *src = map(int, args.split(","))
        values = [mem[a] for a in src]
        states.append([mem.get(a, 0) for a in range(1, 5)])
        slow.append([v for a, v in zip(src, values) if a > 4 and d <= 4 and op != "mul"])
        if op == "mul":
            products.append((len(states) - 1, {v for a, v in zip(src, values) if a <= 4 and v}))
        mem[d] = 0 if op == "mul" else values[0] if op == "copy" else values[0] ^ values[1]
    choices = []
    for i, (l, _) in enumerate(products):
        demands = set()
        for j, (r, ds) in enumerate(products[i:], i):
            demands.update(ds)
            imports = [v for row in slow[l:r+1] for v in row]
            rank0, rank1 = rank(states[l]), rank(demands)
            rel = rank([*states[l], *demands]) - rank0
            assert rank([*states[l], *imports, *demands]) == rank([*states[l], *imports])
            choices.append(dict(i=i, j=j, l=l, r=r, distinct=len(demands),
                                rank=rank1, relative=rel, universal=max(0,rank1-4),
                                actual=len(imports), operands=sorted(demands)))
    def optimum(key):
        best = [(0, [])]
        for j in range(len(products)):
            options = [(best[c["i"]][0]+c[key], best[c["i"]][1]+[c])
                       for c in choices if c["j"] == j and c[key]]
            best.append(max([best[-1], *options], key=lambda x:(x[0],len(x[1]))))
        return best[-1]
    used = defaultdict(list)
    for i, (_, ds) in enumerate(products):
        for d in ds:
            used[d].append(i)
    candidates = [c for c in choices if c["universal"] and
                  sum(any(a <= c["i"] < b <= c["j"] for a,b in zip(used[d], used[d][1:]))
                      for d in c["operands"]) >= 5]
    return dict(product_count=len(products), actual_total=sum(map(len, slow)),
                blocks_with_rank_five=sum(c["universal"]>0 for c in choices),
                crossing_five_count=len(candidates), first_crossing=candidates[:1],
                universal=optimum("universal"), relative=optimum("relative"))

if __name__ == "__main__":
    result = probe(Path("candidate/best_4x4.ir"))
    print({k: (v[0] if k in ("universal","relative") else v) for k,v in result.items()})
    Path("work/window_rank.json").write_text(json.dumps(result,indent=2)+"\n")
