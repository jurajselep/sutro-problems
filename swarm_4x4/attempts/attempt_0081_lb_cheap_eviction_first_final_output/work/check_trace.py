"""Check the common-cut charges against a complete valid IR."""
from pathlib import Path
from matmul import matmul as mm


def physical_ops(ops):
    for opcode, addresses in ops:
        dest, *sources = addresses
        if opcode != "copy" and len(sources) == 1:
            sources.insert(0, dest)
        yield dest, sources


def check(path):
    ir = path.read_text()
    score = mm.score_4x4(ir)
    inputs, parsed, outputs = mm._parse(ir)
    ops = list(physical_ops(parsed))
    seen = set()
    cut = None
    for index, (_, sources) in enumerate(ops, 1):
        seen.update(set(sources).intersection(inputs))
        if len(seen) >= 30:
            cut = index
            break
    unread = len(inputs) - len(seen)
    assert cut is not None and unread in (1, 2)
    suffix = ops[cut:]
    overwritten = set()
    first_reads = set()
    for dest, sources in suffix:
        first_reads.update(set(sources) - overwritten)
        overwritten.add(dest)
    permanent = set(outputs) - overwritten
    reused = permanent & first_reads
    operands = first_reads - permanent
    live = operands | permanent
    assert len(live) >= 20 + unread
    print(f"{path}: score={score}, cut={cut}, unread={unread}, live={len(live)}")
    all_reads = [address for _, sources in ops for address in sources] + outputs
    for lo, hi in ((0, 4), (4, 9), (9, 16)):
        counts = [sum(lo < a <= hi for a in group) for group in (permanent, operands, seen)]
        assert counts[0] + counts[1] <= hi - lo and counts[2] <= hi - lo
        print(f"  cells {lo + 1}..{hi}: permanent={counts[0]}, operands={counts[1]}, seen={counts[2]}")
        actual = sum(a > hi for a in all_reads)
        pending = sum(a > hi for a in set(outputs) - permanent)
        resident = sum(a <= hi for a in live)
        seen_cheap = sum(a <= hi for a in seen)
        floor = 52 + pending + sum(a > hi for a in reused) - resident - seen_cheap
        assert actual >= floor
        print(f"  above {hi}: actual={actual}, cut_floor={floor}, pending={pending}")


if __name__ == "__main__":
    import sys

    for argument in sys.argv[1:]:
        check(Path(argument))
