"""Couple pure ADD/SUB sources by instruction and share them across tiers."""
from collections import Counter
from pathlib import Path
import sys



def search(row, incidence, directions):
    c, n0, n1, n4, m4, _, t0, p, _, _, r9, _, _, d = row
    for clean in range(c, 33):
        # Use the same distinct-direction floor for the missed and the clean basis lists.
        need = max(directions, incidence(clean, p) - 2*p)
        for adds in range(min(n0//2, n1) + 1):
            if need > 32 + adds + d:
                continue
            # Every counted pure ADD/SUB gets two qzero reads, and a useful one
            # needs a read >1. Here 'adds' counts only different-address ones.
            # A same-address ADD/SUB may have qzero reads but cannot touch two
            # distinct input directions. Charge at most one touch per residual read.
            copies = min(n0-2*adds, n1-adds, n0-32+clean)
            if copies < 0:
                continue
            for n9 in range(max(0, 23-c), min(n4, r9-8) + 1):
                m9 = min(m4, r9-8-n9)
                if m9 < 0:
                    continue
                missed4 = max(0, 28-n4)
                missed9 = max(0, 23-n9)
                if 4*missed4 > m4 or 4*missed9 > m9:
                    continue
                roots4 = 4 + m4 - 3*min(1, missed4) + d
                roots9 = 9 + m9 - 3*min(1, missed9) + d
                if need > roots4 + adds + min(copies, n4):
                    continue
                if need > roots9 + adds + min(copies, n9):
                    continue
                return (clean, need, adds, copies, n9, m9)
    return None


def main(path, visibility=False):
    def incidence(c, p):
        floor = max(120 + (5*c+3)//4, 121 if p < 40 else 120)
        if (visibility and p <= 38) or 4*p < 152+3*c+(c+3)//4:
            floor = max(floor, 122+c+c//4)
        return floor

    counts = Counter()
    for index, line in enumerate(Path(path).read_text().splitlines(), 1):
        row = list(map(int, line.split()))
        witness = search(row, incidence, incidence(row[0], row[7])-2*row[7])
        counts[witness is not None] += 1
        print(index, witness)
    print('matched rows', counts[True], 'rejected rows', counts[False])


if __name__ == '__main__':
    main(sys.argv[1], '--visibility' in sys.argv[2:])
