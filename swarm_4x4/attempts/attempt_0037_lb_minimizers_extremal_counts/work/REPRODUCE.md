# Integer relaxation and cut

Run from the attempt directory.

```sh
GENERAL=1 SLACK=1 LINEAR=4 ../../.venv/bin/python ../attempt_0032*/work/probe.py 4
../../.venv/bin/python work/extrema.py --arrival 4 > work/extrema.jsonl
../../.venv/bin/python work/project.py > work/projections.json
../../.venv/bin/python work/extrema.py --arrival 4 --weighted --min-only > work/weighted.jsonl
../../.venv/bin/python work/exact.py > work/exact.log
work/check-lean.sh
```

The replay flags recover the exact 38-product witness in attempt 0032's log. Its invocation was not logged, so optional flags are an inference. The independent implementation encodes the same nonincreasing tier-four arrival table as threshold implications. The enumerator fixes the objective at the proven minimum, uses the verified individual endpoints for propagation, and deduplicates all solved assignments by projected counts. Z3 independently checks infeasibility outside every endpoint interval and exhibits satisfiability at each endpoint using exact integer arithmetic.

| Threshold | N (nonmul, Q-zero) | M (mul, Q-zero) | Q (Q-nonzero) | E (exit) |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 32–35 | 76–79 | 70–73 | 16 |
| 1 | 31 | 38–39 | 32 | 15 |
| 4 | 28–29 | 8–14 | 0–1 | 12 |
| 9 | 23–27 | 0–4 | 0–1 | 7–11 |
| 16 | 16–20 | 0–4 | 0–1 | 0–4 |
| 25 | 7 | 0 | 0 | 0 |

Of the 4,520 tier vectors, 2,800 have P=38 and 1,720 have P=39. Every vector has c=0. Individually attainable endpoints can come from different vectors.

For the cut, double the potential counting live low-rank quadratic cells and double the high-rank source charges of first high-rank creations. A live nonzero multiplication adds one low-rank cell in the forward direction. A copy or an add/sub with one quadratic source transfers at most one such cell. With two distinct quadratic sources, two tier-zero events and at least one tier-one event supply at least four units toward the potential and creation charges. Per source the low-rank cell charge and the high-rank source charge are disjoint. A repeated quadratic source can contribute at most one live cell and its two tier-zero events cover the doubled charge. Its sum or difference has zero quadratic projection and cannot be a first high-rank creation. Thus the original essential-product list works even if the backward scan follows a cancellation.

At exit the outputs have no low-rank quadratic cells. The creation hierarchy contributes at least 32 high-rank source charges, giving (2P+64 \\le Q_0+2Q_1). With the unavoidable equality Q1=32, this requires Q0≥2P. The replay's 425 minimizers violate the cut by 3 to 7 units. The new optimum is 426.
