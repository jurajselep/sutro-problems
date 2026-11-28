"""Rebuild the small measured archive case and capture its original seam."""
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
ARCHIVE = next(WORK.parents[1].glob("attempt_0555*")) / "work"
sys.path.insert(0, str(ARCHIVE))
import addition

addition.WORK = WORK / "small"
physical = addition.physical


def capture(files, head, tail, *args):
    (addition.WORK / "seam.txt").write_text(str(len(head) - 1))
    return physical(files, head, tail, *args)


addition.physical = capture
addition.WORK.parent.joinpath("candidate").mkdir(exist_ok=True)
addition.WORK.parent.joinpath("candidate/best_4x4.ir").write_text(
    (WORK.parent / "candidate/best_4x4.ir").read_text()
)
addition.run(200)
