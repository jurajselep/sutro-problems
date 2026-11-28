"""First appearances of independent output forms after a finalization cut."""
from collections import Counter
from pathlib import Path
import sys

ATTEMPTS = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(next(ATTEMPTS.glob("attempt_0207_*/work"))))
from window_probe import build, form_rank, reduction, window


def probe(path):
    cost, states, args, kinds, dsts, quad, ends = build(path)
    stop = max(ends)
    for threshold in (1, 4, 9, 16, 25):
        for cut in (0, *sorted(ends)[:-1]):
            settled = [v for v in ends if v <= cut]
            free = threshold - sum(dsts[v] <= threshold for v in settled)
            if free > 1:
                continue
            rem = set(ends).difference(settled)
            boundary, fresh, groups, _ = window(
                states, args, kinds, dsts, quad, ends, cut, stop)
            project = reduction(quad[v] for v in settled)
            targets = {project(quad[v]) for v in rem}
            assert len(targets) == len(rem) and 0 not in targets
            assert not targets.intersection(project(q) for _, q in fresh.values())
            initial = {project(q) for a,q in boundary if a <= threshold}
            pending = targets.difference(initial)
            floor = len(pending)
            classified = Counter()
            for t in range(cut + 1, stop + 1):
                out = project(quad[t])
                costly = sum(a > threshold and bool(project(quad[v])) for v,a in args[t])
                cheap = sum(a <= threshold and bool(project(quad[v])) for v,a in args[t])
                classified["high"] += costly
                classified["low"] += cheap
                if out not in pending:
                    continue
                assert costly or cheap > 1
                # Identical-address double reads cancel.
                assert costly
                pending.remove(out)
            assert not pending
            ranks = {r: len(g) for r,g in sorted(groups.items())}
            print(path.name, cost, "threshold", threshold, "finalized", len(settled),
                  "free", free, "residual ranks", ranks, "expensive floor", floor,
                  "projected actual (cheap, expensive)", (classified["low"], classified["high"]))


if __name__ == "__main__":
    for name in sys.argv[1:]:
        probe(Path(name))
