"""Delay one permanent write on the cancellation control to get two rank groups."""
from pathlib import Path
import sys

from tagged_ports import build


def create(source, destination):
    cost, _, _, _, addresses, _, finals = build(source)
    assert cost == 703
    first, *_, eighth = sorted(finals)[:8]
    lines = source.read_text().splitlines()
    output = addresses[first]
    # Index 0 is the input-address line, so gate t occupies index t.
    lines.insert(eighth + 1, f"copy {output},{output}")
    destination.write_text("\n".join(lines) + "\n")
    new_score, *_ = build(destination)
    print(f"{destination.name} {new_score}")


if __name__ == "__main__":
    create(*(Path(arg) for arg in sys.argv[1:]))
