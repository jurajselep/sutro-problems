# The 447 frontier after the 485 frequency inequality

The projection uses the Visible condition in attempt 144, including every product count at most 38. The initial scanner enumerates all scalar tuples subject to strict incidence. The second pass enforces the combined, paired, Hall, copy and creation inequalities at thresholds four and nine. The clean frequency is independent of the displayed original frequency. At a fixed number D of distinct actual operands the probe enumerates all clean counts 0–32. These D values describe the arithmetic relaxation.

| D | Frequent c | Products P | Rows at cap 447 | Last integer K survived |
|--:|--:|--:|--:|--:|
| 50 | 0 | 36 | 10 | 488 |
| 51 | 1 | 36 | 10 | 487 |
| 50 | 2 | 37 | 1 | 486 |
| 48 | 2 | 38 | 1 | 486 |
| 43 | 2 | 40 | 1 | Through 520, the largest value tested |

Every one of the 23 rows has exactly one compatible D. All have E4=12, R16=20 and R25=10. An extra charge at any of these three tiers under the other equality conditions would exclude all 23.

| Cap | K=485 | K=486 | K=487 | K=488 | K=489 |
|--:|--:|--:|--:|--:|--:|
| 447 | 23 | 23 | 21 | 11 | 1 |
| 448 | 502 | 467 | 370 | 196 | 20 |
| 449 | 5,173 | 4,613 | 3,352 | 1,806 | 221 |

K replaces 485 in the frequent incidence inequality under the same visibility condition. With R25≥11, all 447 entries become zero. At cap 448 the counts become 23, 23, 21, 11, 1. The checked incidence theorem supplies K=485, while raising K or R25 is a sensitivity experiment.

## The row that escapes K=489

The row is [2,44,29,26,10,3,196,40,36,12,34,20,10,0] in scanner order. It forces D=43 and clean frequency 2. Paired operand covers at both tiers give the tight caps on D+2P. Hall bounds at both tiers determine the limit on 2(D+2P)+32-clean. The row fails the visibility condition even after substituting the exact D. Attempt 149 studies its seven-character obstruction.

Run python3 work/probe447.py from the attempt folder to reproduce. The complete JSON records scanner and row-stream SHA-256 digests, individual timings, feasible clean ranges and the tightest inequalities per row. Scanning cap 447 took 0.02 seconds and filtering it took 0.03 seconds on this host. The 449 run filtered 245,382 rows in under one second.
