"""Project independent searches onto one graph keyed by copy-free arithmetic order."""
from collections import Counter
import gzip
from pathlib import Path
import struct
import sys

from audit import records, decompile_semantics, parse_ir_to_ssa


def merge(prefixes, output):
    orders, local, references = {}, {}, []
    for prefix in prefixes:
        ids = {}
        for score, ident, flag, ir in records(prefix.with_suffix(".irpack")):
            if score != 665:
                continue
            program, _ = parse_ir_to_ssa(ir)
            meanings = decompile_semantics(program)
            key = b"".join(
                struct.pack("<H", 32 + 16 * meanings[op.dest][1] + meanings[op.dest][2])
                for op in program.ops if op.code != "copy"
            )
            index = orders.setdefault(key, len(orders))
            ids[ident] = index
            if index == len(references):
                references.append((prefix.name, ident))
        local[prefix] = ids

    parent = list(range(len(orders)))
    size = [1] * len(orders)

    def find(v):
        root = v
        while parent[root] != root:
            root = parent[root]
        while parent[v] != v:
            parent[v], v = root, parent[v]
        return root

    def unite(v, w):
        a, b = find(v), find(w)
        if a != b:
            if size[a] < size[b]:
                a, b = b, a
            parent[b] = a
            size[a] += size[b]

    links, moves = set(), 0
    with gzip.open(output, "wt") as graph:
        for index, (archive, ident) in enumerate(references):
            graph.write(f"V {index} {archive} {ident}\n")
        for prefix, ids in local.items():
            for line in prefix.with_suffix(".edges").read_text().splitlines():
                src, dst, *cut, flag = line.split()
                if flag not in ("V", "R"):
                    continue
                a, b = ids[int(src)], ids[int(dst)]
                links.add((a,b))
                unite(a,b)
                moves += 1
                graph.write(f"E {a} {b} {prefix.name} {src} {dst} {' '.join(cut)} {flag}\n")
    components = Counter(find(v) for v in range(len(orders)))
    print("arithmetic orders", len(orders), "directed edges", len(links), "moves", moves,
          "components", len(components), "largest", sorted(components.values(), reverse=True)[:12])


if __name__ == "__main__":
    merge([Path(p) for p in sys.argv[2:]], Path(sys.argv[1]))
