"""Replay archive scores, arithmetic-order identities and fixed-route price cuts."""
import argparse
from collections import Counter
import importlib.util
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SWARM = HERE.parents[2]
sys.path[:0] = [str(SWARM.parent), str(next((SWARM / "attempts").glob("attempt_0097*")) / "work")]
from exact_alloc import decompile_semantics, extract_liveness_and_cliques, parse_ir_to_ssa
from price_boundary import price
from matmul import score_4x4


def records(path):
    with path.open("rb") as archive:
        for header in archive:
            size, cost, vertex, kind = header.split()
            data = archive.read(int(size))
            assert len(data) == int(size)
            yield int(cost), int(vertex), kind, data.decode()


def verify(path):
    module = importlib.util.spec_from_file_location("evaluator", SWARM / ".locked_eval/evaluator.py")
    evaluator = importlib.util.module_from_spec(module)
    module.loader.exec_module(evaluator)
    evaluator.verify_golden_hashes()
    return evaluator.independent_verify_ir(path.read_text())


def audit(prefix, reprice, stride):
    total = Counter()
    pricing = Counter()
    known, nodes, signatures = set(), set(), set()
    for cost, vertex, kind, ir in records(prefix.with_suffix(".irpack")):
        assert score_4x4(ir) == cost
        prog, _ = parse_ir_to_ssa(ir)
        semantics = decompile_semantics(prog)
        order = tuple(semantics[op.dest] for op in prog.ops if op.code != "copy")
        if kind in (b"S", b"V", b"R"):
            assert order not in known and vertex == len(nodes) and cost == 665
            known.add(order)
            nodes.add(vertex)
        total[kind.decode(), cost] += 1
        if reprice and cost == 665 and (vertex < 3 or vertex % stride == 0):
            _, birth, end, reads, _, _ = extract_liveness_and_cliques(prog)
            signature = tuple(sorted(zip(birth, end, reads)))
            if signature in signatures:
                continue
            signatures.add(signature)
            status, bound, witness = price(prog)
            pricing[status, bound] += 1
            if witness is not None:
                assert score_4x4(witness) == bound
                path = prefix.with_suffix(".reprice.ir")
                path.write_text(witness)
                print("repricing exit", vertex, bound, path, flush=True)
                reprice = False
    edges = set()
    links = {v: set() for v in nodes}
    for line in prefix.with_suffix(".edges").read_text().splitlines():
        parent, child, *cut, kind = line.split()
        p, c = int(parent), int(child)
        if kind not in ("R", "V"):
            continue
        assert p in nodes and c in nodes
        edges.add((p,c,*cut))
        links[p].add(c)
        links[c].add(p)
    components = []
    remaining = set(nodes)
    while remaining:
        stack = [remaining.pop()]
        size = 0
        while stack:
            current = stack.pop()
            size += 1
            next_vertices = links[current] & remaining
            remaining -= next_vertices
            stack += next_vertices
        components.append(size)
    print(prefix, "scores", dict(total), "edges", len(edges),
          "weak components", sorted(components, reverse=True), "pricing", dict(pricing), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("paths", nargs="+", type=Path)
    parser.add_argument("--reprice", action="store_true")
    parser.add_argument("--stride", type=int, default=1)
    parser.add_argument("--verify", action="store_true")
    opts = parser.parse_args()
    for path in opts.paths:
        if opts.verify:
            print(verify(path))
        else:
            audit(path, opts.reprice, opts.stride)
