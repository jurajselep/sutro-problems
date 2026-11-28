"""Exercise a genuine replacement by recomputation through a cancellation feeding a final output."""
from pathlib import Path

from exact_cut_support import profile


def main():
    work = Path(__file__).resolve().parent
    source = work.parent / 'candidate/best_4x4.ir'
    lines = source.read_text().splitlines()
    assert lines[1] == 'mul 40,1,3'
    lines[1:2] = ['mul 90,1,3', 'mul 40,1,3', 'copy 91,90', 'sub 92,91,40']
    lines.insert(-1, 'add 1,1,92')
    variant = work / 'recompute_copy.ir'
    variant.write_text('\n'.join(lines) + '\n')
    profile(source, 25)
    profile(variant, 25, certificate=work / "recompute_copy-duals.json")


if __name__ == '__main__':
    main()
