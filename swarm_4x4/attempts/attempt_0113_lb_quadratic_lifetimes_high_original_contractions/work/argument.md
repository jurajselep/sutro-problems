# Untouched high coordinates at a rank cut

Fix a trace split immediately after the critical multiplication. For each original input index `u` never read in the prefix, every prefix-end memory value `w` satisfies `iota(q(w),u)=0`. At every other address this follows by propagation of absence of `u`. At the original address, either its original value remains, with zero quadratic part, or the overwriting gate used no occurrence of `u`.

Let `z` be any Boolean linear functional annihilating the two linear operands of every nonzero alternating product in the remaining suffix. Then `z(iota(q,u))` remains zero for every available quadratic. COPY transports the value and ADD/SUB preserve the invariant by linearity. For a product with operand forms `x,y`, contraction is `x[u] y + y[u] x`, both terms killed by `z`. Thus every target output has zero contraction at `u`. The kernel theorem `target_zero` includes these hypotheses on the actual running program. `partner_zero` turns the output statement into vanishing on a specific matched unit.

In a 35-live equality case with R25=10 and no reads above 25 before the critical multiplication, each high original is among the ten live high addresses because it has to be read. On a valid trace, its sole read cannot be an exit or a multiplication: `sole_read_nonmul` is a consequence of the four-use inequality. The critical multiplication cannot read a high original, so the prefix *including this gate* satisfies the theorem's unread hypothesis for each such original.

If `u=A[i,k]` is high, varying the target column `j` shows `z(e_B[k,j])=0` for every `j`. If `u=B[k,j]` is high, varying output row `i` gives `z(e_A[i,k])=0` for every `i`. When `z` also annihilates all pure reads in the remaining suffix, `original_zero_of_pureReads` proves `z(e_u)=0` additionally. A product-only annihilator may lack this extra property.

## Placement enumeration

Take a one-sided family `z_A[i,k] = r[i] t[k]`, `z_B=0`, with a fixed nonzero output-row vector `r` and `t` ranging over a subspace of dimension `d`. Denote its union of supported inner indices by `K`, with `|K| ≥ d`. The partner restriction excludes every `B[k,j]` for `k∈K` from the high set. The all-pure-read condition additionally excludes each `A[i,k]` with `r[i]=1` and `k∈K`. Transposition gives the alternative one-sided family.

For existential feasibility one may take `r` to be a single coordinate and the inner subspace to be the coordinate span of any `d` eligible indices. These choices attain the indicated maximum and prove the enumeration counts all admissible subsets, with no double counting of subsets permitting several flags. The C++ executable enumerates both 16-bit halves of each placement with 7–10 high originals, reporting the count admitting either a row or a column family. It tests the stated restrictions alone, not the existence of a full matrix multiplication trace. For instance seven original A inputs outside row zero can all be high when `r=e₀` and `d=4`.

To reproduce, run `c++ -std=c++20 -O3 work/placements.cpp -o /tmp/sutro443placement` in the attempt directory, then run `/tmp/sutro443placement`. Counts are in `work/placements.log`.
