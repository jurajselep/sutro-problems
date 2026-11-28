"""Graft equal fresh products born on opposite sides of an output write."""
from pathlib import Path

from epoch_ports import ATTEMPTS, build


def graft(source, first_cut, early, late, early_addr, late_addr, target_file, restore=()):
    _, states, _, _, dsts, quad, finals = build(source)
    cut, separator, target = sorted(finals)[first_cut - 1:first_cut + 2]
    if restore:
        assert all(states[t][early_addr] == states[cut][early_addr]
                   for t in range(cut, target + 1))
        assert not quad[states[cut][early_addr]]
    out = dsts[target]
    inserts = {
        cut: early,
        separator: late,
        target: (f"add {out},{out},{early_addr}", f"sub {out},{out},{late_addr}", *restore),
    }
    lines = source.read_text().splitlines()
    result = [lines[0]]
    for step, line in enumerate(lines[1:-1], 1):
        result.append(line)
        result.extend(inserts.get(step, ()))
    result.append(lines[-1])
    Path(target_file).write_text("\n".join(result) + "\n")


def main():
    one_cheap = next(ATTEMPTS.glob("attempt_0264_*/work/one_cheap_rank8.ir"))
    graft(one_cheap, 3, ("mul 4,10,26",), ("mul 100,10,26",), 4, 100,
          "work/epoch_cancel.ir")
    graft(one_cheap, 3, ("mul 4,14,26",), ("mul 100,14,26",), 4, 100,
          "work/epoch_cancel_unfinished.ir")
    mixed = next(ATTEMPTS.glob("attempt_0325_*/work/mixed_rank_cancel.ir"))
    graft(mixed, 7, ("copy 100,4", "mul 4,2,3"), ("mul 101,2,3",), 4, 101,
          "work/epoch_mixed.ir", ("copy 4,100",))


if __name__ == "__main__":
    main()
