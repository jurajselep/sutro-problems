"""Remove the canceled ADD/SUB in the two observed best witnesses."""
from pathlib import Path
import sys

from inverse import WORK, score_4x4, trace

for filename in sys.argv[1:]:
    path = Path(filename)
    lines = path.read_text().splitlines()
    _, ops, _ = trace(path)
    sub_index, = (i for i, (op, _, _) in enumerate(ops) if op == "sub")
    _, dest, (superset, subset) = ops[sub_index]
    assert dest == superset
    assert ops[sub_index + 1] == ("add", dest, (subset, dest))
    add_index = sub_index - 1
    if ops[add_index] != ("add", dest, (subset, dest)):
        # The intermediate ADD reads the same cell and leaves the subset untouched.
        op, dst, src = ops[add_index]
        assert op == "add" and dst == dest and dest in src and subset not in src
        add_index -= 1
        assert ops[add_index] == ("add", dest, (subset, dest))
    ir = "\n".join(line for index, line in enumerate(lines)
                   if index not in {add_index + 1, sub_index + 1}) + "\n"
    score = score_4x4(ir)
    print(path.name, score_4x4(path.read_text()), score)
    (WORK / f"{path.stem}-canceled.ir").write_text(ir)
