"""Refine the accepted scalar projection by retaining the common distinct count."""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[2] /
    "attempt_0073_lb_operand_pairs_four_cell_pairs" / "work"))
from joint_probe import NAMES, enumerate_rows


WITNESS_ROW = (0, 44, 31, 28, 10, 1, 190, 38, 35, 12, 34, 20, 8, 0)


def verify_row(row, distinct):
    """Check the frozen scalar rows directly in integer arithmetic."""
    c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, cancels = row
    arrival = 3*n4 + m4
    assert 438 == t0 + n1 + p + q1 + n4 + m4 + q4 + e4 + r9 + r16 + r25 + 31
    assert all((
        32 <= c+n0, 31 <= c+n1, 28 <= c+n4,
        n0+2*p+64 <= t0, n0+3*p+32+cancels <= t0,
        536+5*c <= 2*t0+2*m4+4*p, p+32+2*cancels <= 2*q1,
        528+5*c <= 4*(n1+m4+q1)+6*p, 93 <= arrival+3*q4,
        12 <= e4, 13 <= e4+q4, 196 <= t0+m4,
        656+3*c <= 2*t0+2*n0+4*m4+4*p,
        756 <= 2*t0+2*n0+4*r9+c+4*p, 34 <= r9, 20 <= r16, 8 <= r25,
        538+5*c <= 2*t0+2*m4+4*p or 408+5*c <= 2*n0+2*m4+8*p,
        588+3*c <= 2*t0+2*r9+4*p or 522+3*c <= 2*t0+2*r9+2*p,
        q4 >= 3 or 96 <= arrival+2*q4,
        480+5*c <= 4*distinct+8*p,
        distinct <= min(covers(row)),
    ))


def covers(row):
    c, n0, n1, _, m4, _, t0, p, _, _, r9, _, _, cancels = row
    assert c == 0
    return (
        (n0 + m4 + 36 + 2*cancels) // 2,  # combined_cover at four
        4 + m4 + n1 + cancels,  # paired_cover at four
        r9 - 21 + c + n1 + cancels,  # paired_cover at nine
        (t0 + m4 + 36 - 2*(p+32)) // 2,  # original covers at four
        (t0 + r9 - 21 + c + 41 - 2*(p+32)) // 2,  # original covers at nine
    )


if __name__ == "__main__":
    assert not enumerate_rows(437, True)
    rows = enumerate_rows(438, True)
    verify_row(WITNESS_ROW, 44)
    assert WITNESS_ROW in rows
    print("Witness", dict(zip(NAMES, WITNESS_ROW)), "cover caps", covers(WITNESS_ROW))
    for row in sorted(rows):
        p = row[7]
        assert 120 - 2*p == min(covers(row)), (row, covers(row))
        verify_row(row, 120 - 2*p)
        print("P, D and cover caps:", p, 120 - 2*p, covers(row))
