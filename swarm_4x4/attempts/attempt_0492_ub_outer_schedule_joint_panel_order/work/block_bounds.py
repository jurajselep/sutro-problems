"""Replay precisely the block candidates whose first exact solve timed out."""
from ast import literal_eval
import sys

from block import TileProbe, WORK

prior = WORK.parents[1] / "attempt_0429_ub_outer_schedule_joint_panel_order" / "work"
sys.path.insert(0, str(prior))
from audit import integer_floor


def main():
    anchor = TileProbe(WORK / "control.ir")
    for mode in ("quick", "partial", "fuse", "rectangles"):
        path = WORK / f"block-{mode}.log"
        reduction = mode if mode in ("partial", "fuse") else "retain"
        floors = []
        for line in path.read_text().splitlines():
            if not line.startswith(("('A'", "('B'")):
                continue
            label, _, exact, _ = line.rsplit(maxsplit=3)
            if int(exact):
                continue
            tag = literal_eval(label)
            if len(tag) == 4:
                fixed, ids, lines, route = tag
                contracted = ids
            else:
                fixed, ids, contracted, lines, route = tag
            pg = anchor.build(fixed, ids, lines, route, contracted=contracted, reduction=reduction)
            floor = integer_floor(pg)
            floors.append(floor)
            print(mode, tag, floor)
        print("summary", mode, len(floors), min(floors, default=None))


if __name__ == "__main__":
    main()
