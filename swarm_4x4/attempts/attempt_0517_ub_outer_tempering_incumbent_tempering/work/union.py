"""Union the arithmetic-order graphs and score every concrete IR emission."""
import argparse
from collections import Counter
from pathlib import Path

from audit import records
from score import score_4x4


def order(ir):
    memory = [0]*65
    lines = ir.splitlines()
    for i,address in enumerate(map(int,lines[0].split(",")),1):
        memory[address] = i
    result = bytearray()
    for line in lines[1:-1]:
        kind, operands = line.split()
        dest,x,*rest = map(int,operands.split(","))
        a = memory[x]
        if kind == "copy":
            memory[dest] = a
            continue
        b = memory[rest[0]]
        if kind == "mul":
            if a > b:
                a,b = b,a
            ar,ak = divmod(a-1,4)
            bk,bc = divmod(b-17,4)
            assert a <= 16 < b and ak == bk
            tag = 32+16*(4*ar+bc)+(1<<ak)
        else:
            assert kind == "add" and (a-32)//16 == (b-32)//16
            tag = ((a-32)|(b-32))+32
        memory[dest] = tag
        result.extend((tag & 255,tag >> 8))
    return bytes(result)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("prefix",type=Path,nargs="+")
    parser.add_argument("--seams",type=Path,nargs="*",default=[])
    args = parser.parse_args()
    all_orders = {}
    concrete_edges = 0
    quotient_edges = set()
    representatives = []
    def identify(key):
        if key not in all_orders:
            idx = len(representatives)
            all_orders[key] = idx
            representatives.append(idx)
        return all_orders[key]
    def find(v):
        while representatives[v] != v:
            representatives[v] = representatives[representatives[v]]
            v = representatives[v]
        return v

    emitted = Counter()
    roots = []
    base_mapping = None
    for prefix in [*args.prefix,*args.seams]:
        seam = prefix in args.seams
        mapping = dict(base_mapping) if seam else {}
        local_order = set()
        scores = Counter()
        depth = {0: 0}
        leaf_ir = None
        by_id = {}
        for idx, cost, ir in records(prefix.with_suffix(".irs")):
            assert cost == score_4x4(ir)
            scores[cost] += 1
            if cost != 665:
                continue
            key = order(ir)
            assert key not in local_order
            local_order.add(key)
            mapping[idx] = identify(key)
            by_id[idx] = ir
        if not seam:
            roots.append(mapping[0])
        if base_mapping is None:
            base_mapping = mapping
        local_edges = 0
        with prefix.with_suffix(".edges").open() as file:
            for line in file:
                parent,child,dep,*_ = map(int,line.split())
                if child < 0:
                    continue
                a,b = mapping[parent],mapping[child]
                assert a != b
                quotient_edges.add((a,b))
                representatives[find(b)] = find(a)
                local_edges += 1
                if not seam and child not in depth:
                    assert depth[parent]+1 == dep
                    depth[child] = dep
        if not seam:
            assert len(depth) == len(local_order)
            leaf = max(depth,key=depth.get)
            leaf_ir = by_id[leaf]
            prefix.with_suffix(".deep.ir").write_text(leaf_ir)
        concrete_edges += local_edges
        emitted.update(scores)
        print(prefix,dict(scores),"edges",local_edges,"depth",max(depth.values()),flush=True)
    components = Counter(find(v) for v in range(len(representatives)))
    print("DONE scores",dict(emitted),"orders",len(all_orders),"concrete_edges",concrete_edges,
          "distinct_directed_edges",len(quotient_edges),"components",sorted(components.values(),reverse=True),
          "roots",[(k,find(k)) for k in roots],flush=True)


if __name__ == "__main__":
    main()
