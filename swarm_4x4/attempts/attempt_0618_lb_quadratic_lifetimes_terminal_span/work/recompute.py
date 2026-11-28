"""Add a genuine physical recomputation pair and a copy to the frozen witness."""
from pathlib import Path

path = Path("candidate/best_4x4.ir")
inputs, first, *tail = path.read_text().splitlines()
assert first == "mul 40,1,3"
fresh = [
    "copy 101,40",
    "mul 102,1,3",
    "mul 103,1,3",
    "add 104,101,102",
    "sub 40,104,103",
]
Path("work/recompute.ir").write_text("\n".join([inputs, first, *fresh, *tail]) + "\n")
