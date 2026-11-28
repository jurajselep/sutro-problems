"""Replay exact per-tier allocation on copies of the fixed-address controls."""
import argparse
from pathlib import Path
import runpy
from shutil import copyfile

from image_ports import ATTEMPTS


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("controls", type=Path, nargs="+")
    args = parser.parse_args()
    allocator = next(ATTEMPTS.glob("attempt_0441_*/work/color_controls.py"))
    # The earlier standalone script reads sys.argv at module scope.
    import sys
    sys.argv = [str(allocator)]
    color = runpy.run_path(str(allocator))["color"]
    for source in args.controls:
        target = Path(__file__).parent / source.name
        if source.resolve() != target.resolve():
            copyfile(source, target)
        print(target.name, color(target), flush=True)
