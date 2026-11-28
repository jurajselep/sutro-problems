# Rounded lower-bound certificate

The variables are the scalar counts in LowerBound.lean. K is the number of
high-rank creations, M9 is the multiplication-operand count above address 9,
and P is the exact essential product count.

| Established inequality | Multiplier |
| --- | ---: |
| 2 T0 + 2 N0 + 4 M9 + 4 P − 3 c − 4 K ≥ 508 | 1 |
| K ≥ 32 | 4 |
| R9 + c − M9 ≥ 31 | 4 |
| E4 ≥ 12 | 1 |
| E4 + Q4 ≥ 13 | 1 |

The third row adds N9 + c ≥ 23 to E9 + Q9 ≥ 8 and substitutes the exact
split R9 = N9 + M9 + E9 + Q9. The bound E9 + Q9 ≥ 8 follows from
the last-product spill argument specialized to nine cells.

The weighted sum is
`2 T0 + 2 N0 + 4 R9 + 4 P + c + 2 E4 + Q4 ≥ 785`.
Divide by 2. Rounding the coefficients of c and Q4 from 1/2 up to 1
preserves the inequality because their values are nonnegative. The left side
is now integral, so round the right side from 785/2 up to 393.

For replay, run `PYTHONDONTWRITEBYTECODE=1 ../../.venv/bin/python work/search_cuts.py`
from the attempt directory. The search selects this cut using its equivalent
three-row form and checks both cost caps in Z3.
