"""Independently multiply the saved binary matrices and check their ranks."""
import json
from pathlib import Path

WORK = Path(__file__).resolve().parent


def gf2_rank(rows):
    basis = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return len(basis)


def bitsum(values):
    result = 0
    for value in values:
        result ^= value
    return result


def read_graphs():
    values = iter(map(int, (WORK / "graphs.txt").read_text().split()))
    return {
        key: (directions, [tuple(next(values) for _ in range(3)) for _ in range(products)])
        for key in values
        for directions, products in [(next(values), next(values))]
    }


def verify():
    graphs = read_graphs()
    results = []
    for line in (WORK / "extend.log").read_text().splitlines():
        key, trial, score, *columns = map(int, line.split())
        directions, edges = graphs[key]
        if not columns:
            results.append(dict(id=key, trial=trial, ranks=[]))
            continue
        assert len(set(columns)) == len(columns) == directions and min(columns) > 0
        assert all(0 < col < 2**32 for col in columns)
        map_rows = [
            sum(((col >> row) & 1) << k for k, col in enumerate(columns))
            for row in range(32)
        ]
        ranks = []
        for selector in range(1, 16):
            adjacency = [0] * directions
            for u, v, tag in edges:
                if (selector & tag).bit_count() % 2:
                    adjacency[u] ^= 1 << v
                    adjacency[v] ^= 1 << u
            left = [
                bitsum(row for i, row in enumerate(adjacency) if (u >> i) & 1)
                for u in map_rows
            ]
            compressed = [
                sum(((row & v).bit_count() % 2) << k for k, v in enumerate(map_rows))
                for row in left
            ]
            ranks.append(gf2_rank(compressed))
        assert ranks.count(32) == score
        print(key, len(edges), directions, trial, ranks)
        results.append(dict(id=key, trial=trial, edges=edges, columns=columns, ranks=ranks))
    (WORK / "certificates.json").write_text(json.dumps(results, indent=2) + "\n")


if __name__ == "__main__":
    verify()
