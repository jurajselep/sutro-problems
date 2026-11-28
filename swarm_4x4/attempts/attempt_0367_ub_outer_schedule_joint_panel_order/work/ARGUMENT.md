## Validity of the interface splice

Write (v_{ijS}=sum_{kin S} A_{ik}B_{kj}). A tensor symmetry maps (A_{ik}), (B_{kj}), and (v_{ijS}) to the tags with their row, column, and contraction indices permuted. Under transpose it exchanges (A) and (B) and swaps the output indices. Integer multiplication is commutative, so this map preserves the product identities and disjoint partial-sum additions.

For a suffix, record every SSA value defined before its cut and read by a suffix instruction or an exit. At the prefix cut, bind each of those values to an earlier prefix definition with the transformed tag. Extending the life of a prefix definition is legal in SSA. Fixed-trace allocation pays for any resulting storage pressure. By induction through the suffix, each operand and destination then has its transported tag. Read the transported exit values in canonical row-major order. Trimming gates with no path to an exit preserves the computation.

## Upper-bound search and cutoff screen

A fixed trace has one live interval per SSA definition, with cost equal to its read count times its tier. The allocator enforces (2t-1) cells at tier (t). When the peak live set is (L), we can truncate at the first tier that alone holds (L) values. An assignment using later tiers can move those values into the truncation tier at no greater cost. The allocation-profile deduplication keeps the birth, end, and read count of every interval, up to interchange of inputs born at zero. Exit reads are included.

For cutoff screening, retain the first seven tier capacities and merge all higher tiers into an unlimited tier of cost 8. Any physical allocation maps into this relaxation at no greater cost. For nonnegative integer prices (p_{g,t}) on the first seven tier capacities at each gap (g), every feasible score is at least

[
leftlceil
rac{1}{D}left(
sum_v min_{1le tle 8}
left(D,t,r_v+sum_{gin I_v}p_{g,t}ight)
-sum_{g,tle7}(2t-1)p_{g,t}
ight)ightceil ,
]

where (I_v) is the live interval, (r_v) counts reads, (D=10^6), and (p_{g,8}=0). The floating-point LP only suggests prices. The exclusion test recomputes the displayed bound with integers, including checks that reused prices apply to the new intervals. For a trace that the bound leaves open, the search tries the full exact per-tier allocator.
