# Full-annihilator cuts

Number instructions starting at one. At a nonzero multiplication `g`, let `V` be the GF(2) span of the operand linear forms of all strictly later nonzero multiplications. For each basis functional of its annihilator, retain all 32 coordinates of the contraction of each quadratic. Stacking these blocks defines a single linear projection `C`. The stored port of a value consists of its original 32 linear coefficients followed by `C(q)`. This counts the joint rank across the functionals.

Let `d` be the span dimension of the linear parts of all parity-quadratic-zero sources from `g` onward. Let `h` be the rank of the 16 projected target outputs after quotienting by the one vector `C(q_g)`. Then

```
R25 ≥ reads_above_25_before_g + max(0, d + h − 25).
```

Each later nonzero product projects to zero, and the head product provides just its one seed. Additions, subtractions, and copies preserve linear combinations of ports. The observed pure sources occupy the linear-coordinate block, while the outputs occupy the contraction block. Their quotient rank is `d+h`. At most 25 live cells lie at addresses 1 through 25, and each other live cell needs at least one suffix or exit read. The Lean module supplies the stacked map, its linearity and the zero-product rule; `DependencyPaths.certified_suffix_reads` supplies the general pivot-certificate replay. The ranks in the CSV are trace measurements.

For two cuts `g₁<g₂`, repeat the construction on `[g₁,g₂)`. Use the annihilator of all nonzero multiplication operands strictly after `g₁` within that interval, the head product as its one seed, and every observed source port as witnesses. Its quotient rank `m` guarantees `max(0,m−25)` middle reads. Add that term to the high reads strictly before `g₁` and the suffix floor at `g₂`. The read intervals are disjoint even when they access a common address. `pairs.csv` gives this test for every pair of cuts of measured width at least 35.

## Early annihilator restriction

For a functional `z`, split its 32 coefficients into matrices `A_z,B_z` of size 4 by 4, in input order. Let `a` be the dimension of all columns of all `A_z`, and `b` the dimension of all rows of all `B_z`, across an annihilator basis. An output combination with coefficient matrix `X` has zero stacked contraction exactly when `Xᵀ A_z=0` and `X B_zᵀ=0` for every `z`. Such `X` form a space of dimension `(4−a)(4−b)`. The projected output rank before the seed quotient is therefore `16−(4−a)(4−b)`. The replay checks this formula against direct Gaussian elimination at all 332 measured cuts.

If a critical cut starts with operand span at least 30 and has any nonzero annihilator after its head, a width ceiling of 35 forces the output rank before the seed quotient to be at most 6. Its only possible positive value of that size is 4, so `(a,b)` is `(1,0)` or `(0,1)`. Thus the early missing directions must live on one common row direction or one common column direction across the four inner indices. The direction can be a linear combination of matrix rows or columns. This restricts low-traffic traces but does not eliminate the rowwise case.

## Counterexample scope

The valid score-667 schedule has width exactly 35 before instructions 20, 23, 41, and 45, and no reads above 25 before instruction 45. This refutes the inference of a positive intervening read from two width-35 certificates alone. Other pairs of cuts in the same trace do have positive intervening read counts. All one-based cut indices and scores are reproducible by running `python3 work/probe.py` from this attempt folder.
