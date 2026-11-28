"""Make matched in-place-overwrite controls from the frozen upper-bound witness."""
from pathlib import Path

work = Path(__file__).resolve().parent
lines = (work.parent / "candidate/best_4x4.ir").read_text().splitlines()
assert lines[1] == "mul 40,1,3"
assert 15 not in map(int, lines[0].split(","))

controls = {
    "recompute.ir": ["add 1,1,3", "sub 1,1,3", lines[1]],
    "live_pivot_recovery.ir": ["copy 44,1", "mul 1,1,3", "copy 40,1", "copy 1,44"],
    "live_pivot_recompute.ir": ["add 15,1,3", "mul 1,1,3", "copy 40,1", "sub 1,15,3"],
}
for name, prefix in controls.items():
    (work / name).write_text("\n".join([lines[0], *prefix, *lines[2:]]) + "\n")
