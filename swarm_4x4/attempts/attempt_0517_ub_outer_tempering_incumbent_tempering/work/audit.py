"""Score the archive and check the recorded graph and arithmetic identities."""
import argparse
from collections import Counter
from pathlib import Path

from score import score_4x4


def records(path):
    with path.open() as source:
        for header in source:
            kind, name, score = header.split()
            assert kind == "IR", header
            lines = []
            for line in source:
                if line == "END\n":
                    break
                lines.append(line)
            else:
                raise ValueError(header)
            yield int(name), int(score), "".join(lines)


def arithmetic(ir):
    lines = ir.splitlines()
    memory = {int(addr): i for i, addr in enumerate(lines[0].split(","))}
    sequence = []
    for line in lines[1:-1]:
        code, fields = line.split()
        dest, *sources = map(int, fields.split(","))
        operands = tuple(sorted((memory[s] for s in sources), key=repr))
        result = operands[0] if code == "copy" else (code, operands)
        memory[dest] = result
        if code != "copy":
            sequence.append(result)
    return tuple(sequence)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("prefix", type=Path)
    args = parser.parse_args()
    vertices, depths = {}, {0: 0}
    distinct = set()
    cost_counts = Counter()
    for name, claimed, ir in records(args.prefix.with_suffix(".irs")):
        actual = score_4x4(ir)
        assert claimed == actual, (name, claimed, actual)
        cost_counts[actual] += 1
        if name < 0:
            assert name == -actual and actual < 665
        elif name >= 0:
            order = arithmetic(ir)
            assert actual == 665 and order not in distinct
            distinct.add(order)
        vertices[name] = ir
    count = 0
    with args.prefix.with_suffix(".edges").open() as edges:
        for line in edges:
            parent, child, depth, *_ = map(int, line.split())
            assert parent in depths and parent != child and child in vertices
            if child not in depths:
                assert depth == depths[parent] + 1
                depths[child] = depth
            count += 1
    assert vertices.keys() == depths.keys()
    leaf = max(depths, key=depths.get)
    args.prefix.with_suffix(".deep.ir").write_text(vertices[leaf])
    print(f"scored={sum(cost_counts.values())} costs={dict(cost_counts)} "
          f"orders={len(distinct)} edges={count} deepest={leaf} depth={depths[leaf]}")


if __name__ == "__main__":
    main()
