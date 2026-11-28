"""Measure quadratic barrier ranks from the exact paid versions at the cut."""
import argparse
import runpy
from collections import Counter
from pathlib import Path

peer = next(Path(__file__).resolve().parents[2].glob("attempt_0351_*/work/transfer_probe.py"))
impl = runpy.run_path(str(peer))
extend = impl["extend"]
product = impl["product"]
score_4x4 = impl["score_4x4"]
linear = impl["LINEAR"]


def measure(path):
    source = path.read_text()
    score = score_4x4(source)
    lines = source.strip().splitlines()
    initial = list(map(int, lines[0].split(",")))
    outputs = list(map(int, lines[-1].split(",")))
    mem = {a: 1 << u for u, a in enumerate(initial)}
    reads = []
    for line in lines[1:-1]:
        op, args = line.split()
        dst, *src = map(int, args.split(","))
        operands = [mem[a] for a in src]
        reads.append(list(zip(src, operands, strict=True)))
        if op == "mul":
            mem[dst] = product(*operands, squares=False)
        elif op in ("add", "sub"):
            mem[dst] = operands[0] ^ operands[1]
        else:
            mem[dst] = operands[0]
    pure = {}
    critical = None
    for cut, step in reversed(list(enumerate(reads))):
        extend(pure, [v for _, v in step if not v & ~linear])
        if len(pure) == 32:
            critical = cut
            break
    assert critical is not None
    exit_reads = [(a, mem[a]) for a in outputs]
    all_reads = sum(reads, []) + exit_reads
    suffix = sum(reads[critical:], []) + exit_reads
    metrics = []
    for threshold in (16, 25):
        high = [(a, v) for a, v in suffix if a > threshold]
        basis = {}
        extend(basis, [v & ~linear for _, v in high])
        metrics.append((
            sum(a > threshold for a, _ in all_reads),
            sum(a > threshold for a in initial),
            sum(a > threshold for a, _ in exit_reads),
            len(basis),
        ))
    print(path.name, score, critical, metrics)
    return tuple(m[3] for m in metrics)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", type=Path, nargs="+")
    counter = Counter(measure(path) for path in parser.parse_args().paths)
    print("Cut rank pairs above 16 and 25", dict(sorted(counter.items())))
