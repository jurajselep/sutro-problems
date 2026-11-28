"""Make two consecutive last uses contract distinct output columns."""
from pathlib import Path

source = next(Path("..").glob("attempt_0112*/work/best_r25.ir"))
lines = source.read_text().splitlines()
assert lines[21:33] == [
    "mul 24,1,10", "copy 11,11", "mul 25,3,11", "add 24,24,25",
    "copy 12,12", "mul 25,5,12", "add 84,24,25", "copy 13,13",
    "mul 1,1,13", "copy 14,14", "mul 3,3,14", "add 1,1,3",
]
replacement = [
    "mul 24,1,10",   # row 0 column 2, k=0
    "copy 11,11",
    "copy 12,12",
    "mul 25,5,12",   # row 0 column 2, k=2
    "copy 13,13",
    "copy 14,14",
    "mul 201,3,14",  # row 0 column 3, k=1
    "mul 1,1,13",    # last A[0,0], row 0 column 3
    "mul 3,3,11",    # last A[0,1], row 0 column 2
    "add 24,24,3",
    "add 84,24,25",
    "add 1,1,201",
]
Path("work/staggered_2loss.ir").write_text(
    "\n".join(lines[:21] + replacement + lines[33:]) + "\n"
)

aligned = replacement.copy()
aligned[6] = "mul 201,3,11"
aligned[8] = "mul 3,3,14"
aligned[9] = "add 24,24,201"
aligned[11] = "add 1,1,3"
Path("work/aligned_2loss.ir").write_text(
    "\n".join(lines[:21] + aligned + lines[33:]) + "\n"
)
