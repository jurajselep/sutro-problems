# Cost-449 counter census

Run `bash work/replay.sh --verify` from the attempt directory. This uses the local Rust scan, the project Python environment, the attempt 590 selector certificate archives and cached Lean modules. With no flag, the script regenerates the tables. The verification run independently enumerates the native projection in CP-SAT, rechecks the selector exclusions using integer arithmetic and runs the locked Lean gate.

| Exact products P | Tight native rows | Physical read rows | Endpoint profiles with physical lifts | Full address-counter lifts |
|---:|---:|---:|---:|---:|
| 35 | 120 | 1 | 7 | 462 |
| 36 | 2,285 | 10 | 16 | 11,352 |
| 37 | 853 | 0 | 0 | 0 |
| 38 | 724 | 0 | 0 | 0 |
| 39 | 90 | 5 | 4 | 2,562 |
| 40 | 117 | 5 | 12 | 5,290 |
| 41 | 2 | 0 | 0 | 0 |
| 42 | 1 | 0 | 0 | 0 |
| Total | 4,192 | 21 | 39 | 19,666 |

`P` is the length of the exact essential wedge list. The native projection has zero rows for all other exact product counts. This census counts assignments to proved necessary constraints. It does not assert realizability by a valid IR program.

- `physical_rows.tsv` lists all surviving fourteen-counter rows.
- `address_lifts.tsv` lists every surviving full lift, including each pure non-MUL, pure MUL, quadratic source and exit counter at 9, 16 and 25. The missing reads above 0 and above 1 are reconstructed through exact tier accounting. Exit counts above 0 and 1 are fixed at 16 and 15. All counters above 36 are zero.
- `multiplicities.json` supplies exact multiplicities at each stage, one full witness for every surviving read row and endpoint profile, and one named selector representative with its orbit size per endpoint profile.
- `supplies.tsv` and `joined.tsv` retain the intermediate projections before and after the selector tests.

For threshold S, n, m and q count pure non-MUL, pure MUL, and quadratic source reads, respectively. e counts output reads and r counts source and exit reads combined. d counts cancellation reads, D counts distinct exact operand directions, c is the size of the chosen frequent-direction witness, and clean and mix are the mixed-arrival supply counters. B is the sum of endpoint degree excess above two, Z counts zero-tag leaves, and high and near count selector occupancies of at least 34 and exactly 33.

The Lean duplicate-budget proof charges three extra occurrences for each original input address with no pure non-MUL read. Such an address needs at least four MUL reads. Every cost-449 trace already spends one occurrence at each of its 35 distinct read addresses. Consequently the 20 occurrences above 16 leave room for at most one duplicate, and the ten above 25 leave none. There must be at least 16 pure non-MUL reads above 16 and at least seven above 25. The same budget applies at 9 with its actual read total.

The selector witnesses are representatives that survive the tested necessary inequalities. Their orbit sizes count named mask assignments, independently of the counter lift counts.
