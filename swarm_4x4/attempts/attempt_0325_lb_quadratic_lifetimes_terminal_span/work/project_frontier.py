"""Apply the one-cell unfinished-output count to the cap-448 aggregate rows."""
from collections import Counter
from pathlib import Path


def main():
    source = next(Path("..").glob("attempt_0250_*/work/minimum-rows.log"))
    rows = [tuple(map(int, row.split())) for row in source.read_text().splitlines()[4:]]
    assert len(rows) == 21
    assert {row[9] for row in rows} == {12}
    assert Counter(row[5] for row in rows) == {1: 3, 2: 14, 3: 4}
    for unfinished in range(1, 6):
        floor = unfinished - 1
        survivors = sum(row[5] >= floor for row in rows)
        print(f"At least {unfinished} unfinished after third cheap finalization:"
              f" Q4 >= {floor}, {survivors}/21 survive")


if __name__ == "__main__":
    main()
