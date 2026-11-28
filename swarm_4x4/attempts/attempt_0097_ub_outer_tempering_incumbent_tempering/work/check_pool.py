"""Verify emitted native IRs and reprice shortlisted fixed copy-route traces."""
import sys
import time
from collections import Counter
from pathlib import Path
from exact_alloc import (
    emit_ir_from_ssa, parse_ir_to_ssa, solve_tier_exact, verify_and_score_ir,
    extract_liveness_and_cliques,
)

deadline = time.monotonic() + float(sys.argv[1])
files = [Path(p) for p in sys.argv[2:]]
seen = set()
seen_liveness = set()
counts = Counter()
best = 665
max_reprice = 9000
while time.monotonic() < deadline:
    pending = []
    for pool in files:
        if not pool.exists():
            continue
        for line in pool.read_text().splitlines():
            name, cost, parent, move = line.split()
            if name not in seen:
                pending.append((int(cost), int(parent), int(move), name))
    if not pending:
        time.sleep(.3)
        continue
    # Prefer initial boundary, then compound ties and near exits.
    pending.sort(key=lambda row: (row[1] != 0, row[0], -row[2], row[3]))
    for cost, parent, move, name in pending:
        raw = Path(name).read_text()
        assert verify_and_score_ir(raw) == cost, name
        seen.add(name)
        counts["symbolic"] += 1
        if counts["reprice"] >= max_reprice or time.monotonic() >= deadline:
            continue
        prog, _ = parse_ir_to_ssa(raw)
        _, _, _, reads, cliques, _ = extract_liveness_and_cliques(prog)
        signature = (tuple(reads), tuple(sorted(tuple(c) for c in cliques)))
        if signature in seen_liveness:
            counts["repeat_liveness"] += 1
            continue
        seen_liveness.add(signature)
        cutoff = 665 if cost == 665 else 664
        assign, value, exact = solve_tier_exact(
            prog, cutoff=cutoff, max_tier=8, time_limit=.13
        )
        counts["reprice"] += 1
        counts["proved" if exact else "inconclusive"] += 1
        counts["root" if parent == 0 else "interior"] += 1
        if assign:
            colored = emit_ir_from_ssa(prog, assign)
            assert verify_and_score_ir(colored) == value
            counts["colored"] += 1
            if value < best:
                best = value
                Path("work/exact_best.ir").write_text(colored)
                print("improvement", name, value, parent, move, flush=True)
        if counts["reprice"] % 100 == 0:
            print(counts, "best", best, flush=True)
        if best < 665:
            break
    if best < 665:
        break
print("finished", counts, "best", best, flush=True)
