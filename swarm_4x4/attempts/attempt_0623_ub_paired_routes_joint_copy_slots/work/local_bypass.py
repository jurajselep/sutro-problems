from pathlib import Path
from sys import argv
from matmul import score_4x4

source, output = map(Path, argv[1:])
rows = source.read_text().splitlines()
position = rows.index("sub 2,2,4")
assert rows[position - 1:position + 3] == [
    "add 2,2,4", "sub 2,2,4", "add 4,25,4", "add 21,4,2"
]
proposed = "\n".join(rows[:position-1] + rows[position+1:]) + "\n"
print("archived bridge", score_4x4(source.read_text()), "after direct bypass", score_4x4(proposed))
output.write_text(proposed)
