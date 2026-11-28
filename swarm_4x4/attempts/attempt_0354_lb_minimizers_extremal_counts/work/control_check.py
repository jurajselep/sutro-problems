"""Check both frozen positive traces in the canonical scorer and joined model."""
from pathlib import Path
import sys

from joined_recolor import SWARM, WORK, load_ir, solve, versions_and_ranks

sys.path.insert(0, str(SWARM.parent))
from matmul import score_4x4

paths = (
    (WORK.parent / "candidate/best_4x4.ir", 665, (39, 20)),
    (next((SWARM / "attempts").glob("attempt_0112_*/work/best_r25.ir")), 1038, (91, 13)),
)
for path, score, expected in paths:
    assert score_4x4(path.read_text()) == score
    trace = load_ir(path)
    versions, reads, ranks = versions_and_ranks(trace)
    counters = tuple(sum(versions[i].address > threshold for i, _, _ in reads)
                     for threshold in (16, 25))
    assert counters == expected, counters
    result = solve(trace, "all-originals")
    assert set(ranks) == {4}
    assert result["status"] == "OPTIMAL" and result["cost"] == score
    print(Path(path).name, score, counters, result)
