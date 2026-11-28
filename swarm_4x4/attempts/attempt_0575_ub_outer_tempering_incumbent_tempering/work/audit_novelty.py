"""Count exact arithmetic-order and SSA-routing duplicates of splice witnesses."""
from collections import Counter
import json
from pathlib import Path
import sys

from partition_join import ARCHIVE, ATTEMPTS, trace, value


def signatures(path):
    inputs, ops, outputs = trace(path)
    variables = {addr: i for i, addr in enumerate(inputs, 1)}
    labels = {i: i for i in variables.values()}
    arithmetic = []
    routing = []
    for dest_id, (op, dst, sources) in enumerate(ops, 33):
        nodes = tuple(sorted(variables[a] for a in sources))
        tag = value(op, [labels[v] for v in nodes])
        if op != "copy":
            arithmetic.append((op, tag))
        routing.append((op, *nodes))
        variables[dst] = dest_id
        labels[dest_id] = tag
    return tuple(arithmetic), (tuple(routing), tuple(variables[a] for a in outputs))


if __name__ == "__main__":
    targets = {p: signatures(Path(p)) for p in sys.argv[1:]}
    found = Counter()
    for cost, file in json.loads((ARCHIVE / "census.json").read_text()):
        if cost > 2000:
            continue
        try:
            arithmetic, routing = signatures(ATTEMPTS / file)
        except (KeyError, ValueError):
            continue
        for path, (expected_arithmetic, expected_routing) in targets.items():
            found[path, "arithmetic"] += arithmetic == expected_arithmetic
            found[path, "routing"] += routing == expected_routing
    print(json.dumps({p: {k: found[p, k] for k in ("arithmetic", "routing")} for p in targets}))
