"""Score every length-framed emission and validate arithmetic-order deduplication."""
import argparse
from collections import Counter
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root.parents[2]))
sys.path.insert(0, str(next(root.parent.glob("attempt_0097*")) / "work"))
from exact_alloc import parse_ir_to_ssa, decompile_semantics
from price_boundary import price
import matmul


def records(path):
    with Path(path).open("rb") as stream:
        for header in stream:
            size, cost, vertex, kind = header.split()
            ir = stream.read(int(size))
            if len(ir) != int(size):
                raise ValueError(f"Incomplete emission in {path}")
            yield int(cost), int(vertex), kind.decode(), ir.decode()


def check(path):
    orders = {}
    known = set()
    counts = Counter()
    for cost, vertex, kind, ir in records(path):
        actual = matmul.score_4x4(ir)
        if actual != cost:
            raise ValueError((path, vertex, kind, cost, actual))
        if kind in "VA":
            prog, _ = parse_ir_to_ssa(ir)
            semantics = decompile_semantics(prog)
            key = tuple(semantics[op.dest] for op in prog.ops if op.code != "copy")
            if kind == "V":
                assert vertex == len(orders) and key not in known and cost == 665
                orders[vertex] = key
                known.add(key)
            else:
                assert key == orders[vertex] and cost == 665
        counts[kind, cost] += 1
    print(path, sum(counts.values()), dict(sorted(counts.items())), flush=True)


def allocate(path, limit, sample):
    counts = Counter()
    minimum = 999
    for index, (cost, vertex, kind, ir) in enumerate(records(path)):
        if kind not in "BA" and index % sample:
            continue
        prog, _ = parse_ir_to_ssa(ir)
        status, bound, witness = price(prog)
        counts[status] += 1
        minimum = min(minimum, bound)
        if witness is not None:
            out = Path(path).with_suffix(".exact.ir")
            out.write_text(witness)
            print("exit", index, vertex, kind, bound, out, flush=True)
            break
        if sum(counts.values()) % 100 == 0:
            print("allocation", index, "min", minimum, dict(counts), flush=True)
        if sum(counts.values()) >= limit:
            break
    print("finished", "min", minimum, dict(counts), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("archive", nargs="+")
    parser.add_argument("--allocate", type=int, default=0)
    parser.add_argument("--sample", type=int, default=37)
    args = parser.parse_args()
    for archive in args.archive:
        if args.allocate:
            allocate(archive, args.allocate, args.sample)
        else:
            check(archive)
