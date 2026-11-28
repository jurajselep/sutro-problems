"""Compare binary truncated field-product blocks with the full scalar bound."""
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def gf_mul(left, right):
    result = 0
    while right:
        if right & 1:
            result ^= left
        right >>= 1
        left = ((left << 1) & 15) ^ (3 if left & 8 else 0)
    return result


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return len(basis)


def blocks(forms, left, right):
    size = len(forms[0])
    return [
        sum(forms[gf_mul(u, v)][i] << (size * j) for j, v in enumerate(right))
        for u in left for i in range(size)
    ]


def target():
    source = ROOT / "candidate/lean/Matmul4x4/Proofs/LeafCharacterInverses.lean"
    content = source.read_text().split("private def formRows", 1)[1].split("private def inverseCols", 1)[0]
    return [list(map(int, row.split(", "))) for row in re.findall(r"#\[([0-9, ]+)\]", content)]


def adjacency(edges, size):
    forms = [[0] * size for _ in range(16)]
    for selector in range(1, 16):
        for u, v, tag in edges:
            if (tag & selector).bit_count() % 2:
                forms[selector][u] ^= 1 << v
                forms[selector][v] ^= 1 << u
    return forms


def inspect(name, forms):
    fields = (1, 2, 4, 8)
    size = len(forms[0])
    fixed = fields[:3]
    scans = {
        str(scale): rank(blocks(forms, fixed, [gf_mul(scale, v) for v in fixed]))
        for scale in range(1, 16)
    }
    full = rank(blocks(forms, fields, fields))
    assert full % 4 == 0
    bound = 32 + 6 * (size - 32)
    bin_min = min(map(rank, forms[1:]))
    summary = dict(name=name, directions=size, binary_rank_min=bin_min,
                   truncated_ranks=scans, truncated_bound=bound,
                   scalar_rank=full // 4, scalar_bound=8 + 2 * (size - 32))
    print(name, size, bin_min, max(scans.values()), bound, full // 4,
          summary["scalar_bound"], flush=True)
    return summary


def main():
    classical = target()
    assert len(classical) == 16 and all(len(rows) == 32 for rows in classical)
    for selector in range(16):
        assert classical[selector] == [
            sum(1 << k for k in range(32)
                if sum((classical[1 << bit][i] >> k) & 1 for bit in range(4)
                       if selector >> bit & 1) % 2)
            for i in range(32)
        ]
    control = inspect("classical", classical)
    assert set(control["truncated_ranks"].values()) == {32}
    assert control["scalar_rank"] == 8
    archive = next(ROOT.parent.glob("attempt_0405_*/work/witt_results.json"))
    cases = json.loads(archive.read_text())
    results = [control]
    for case in cases:
        if case["name"] == "classical" or len(case["results"]) != 15:
            continue
        results.append(inspect(case["name"], adjacency(case["edges"], case["directions"])))
    (ROOT / "work/block_results.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    main()
