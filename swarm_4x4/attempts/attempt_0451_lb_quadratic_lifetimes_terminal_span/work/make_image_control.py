"""Generate a pair of final-cut controls with a rank-six wrong-image decoy."""
from pathlib import Path

from image_ports import ATTEMPTS, build


def make(source, target, carry_cheap):
    lines = source.read_text().splitlines()
    assert lines[-4:-1] == ["add 2,1,2", "mul 1,25,41", "add 1,49,1"]
    # X is m0 + m1 + m2. Construct D = m0 + m3 and Y = X + D.
    # The decoy retains m2, the high pivot kept by the pooled fingerprint.
    before_cut = [
        "mul 100,22,29",
        "mul 101,25,41",
        "add 102,100,101",
        "add 103,49,102" if carry_cheap else "add 1,49,102",
    ]
    if carry_cheap:
        before_cut.append("copy 1,49")
        # Erase the original high duplicate. Keep the rank-two difference.
        before_cut.append("copy 49,102")
    before_cut.append("copy 2,2")
    suffix = ["mul 48,25,41", f"add 1,{1 if carry_cheap else 49},48"]
    target.write_text("\n".join([*lines[:-3], *before_cut, *suffix, lines[-1]]) + "\n")
    print(target, build(target)[0])


if __name__ == "__main__":
    source = next(ATTEMPTS.glob("attempt_0264_*/work/one_cheap_rank6.ir"))
    for carry_cheap in [False, True]:
        make(source, Path(f"work/image_carry_{'cheap' if carry_cheap else 'high'}.ir"), carry_cheap)
