"""Create controlled critical separator transitions around the 665 witness."""
from pathlib import Path

lines = Path("candidate/best_4x4.ir").read_text().strip().splitlines()
inputs = list(map(int, lines[0].split(",")))
out = int(lines[-1].split(",")[0])

for name, x, y in [
    ("mixed", 0, 16), ("a_rank_two", 0, 5), ("b_rank_two", 16, 21),
    ("mixed_recomputed", 0, 16),
]:
    before = [f"copy {100+i},{a}" for i,a in enumerate(inputs)]
    before += lines[1:-1]
    before += [f"add 132,{100+x},{100+y}"]
    head = [f"mul 133,{100+x},102"]
    after = [f"copy 134,{100+i}" for i in range(32) if i != x and i != y]
    after += ["copy 134,132", f"add {out},{out},133", f"sub {out},{out},133"]
    if name == "mixed_recomputed":
        after += ["mul 135,101,102", "copy 136,135", "mul 137,101,102",
                  f"add {out},{out},136", f"sub {out},{out},137"]
    Path(f"work/{name}.ir").write_text("\n".join([lines[0], *before, *head, *after, lines[-1]])+"\n")
