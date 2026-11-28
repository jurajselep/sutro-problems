"""Score unique IRs from finished upper-bound attempts and save their local paths."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
import sys

work = Path(__file__).resolve().parent
attempts = work.parents[1]
sys.path.insert(0, str(attempts.parents[1]))
from matmul import score_4x4


def main():
    seen = set()
    scores = []
    rejected = 0
    for folder in sorted(attempts.glob("attempt_*_ub_*")):
        if not (folder / "REPORT.md").is_file():
            continue
        for path in (folder / "work").rglob("*.ir"):
            if path.is_symlink() or not path.is_file():
                continue
            data = path.read_bytes()
            fingerprint = sha256(data).digest()
            if fingerprint in seen:
                continue
            seen.add(fingerprint)
            try:
                score = score_4x4(data.decode())
            except (ValueError, ArithmeticError):
                rejected += 1
                continue
            scores.append((score, str(path.relative_to(attempts))))
    scores.sort()
    (work / "census.json").write_text(json.dumps(scores))
    print("Unique", len(seen), "valid", len(scores), "invalid", rejected, flush=True)
    print("Best costs and counts", sorted(Counter(s for s, _ in scores).items())[:12], flush=True)


if __name__ == "__main__":
    main()
