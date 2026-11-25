# Prior Art & Literature (`PRIOR_ART.md`)

Every entry is labeled `[cited]`, `[inferred]`, or `[unverified]` with source and date.

## Internal Repository Prior Art (`sutro-problems`)

- `2026-11-25` `[cited]` `matmul/submissions/best_667.ir` & `best_667.md` (@jurajselep, 2026-09-20):
  Current 4x4 leaderboard record (**cost 667**). Uses classical 64 `mul`, 48 `add`, 20 `copy` (132 ops, 260 reads, max addr 37). Breakdown: `mul=319, add=178, copy=102, exit=68`. Key mechanisms: (1) places two B inputs (`B[1,0]@1`, `B[0,0]@4`) in ultra-cheap home slots, reads them immediately for row-0 products AND evacuates them (`copy 24,4; copy 25,1`) to tier 5 for later rows; (2) uses 2x1 micro-staging of B (`B[0,2], B[0,1], B[3,0], B[3,3]`) into `addr 1` across pairs of rows; (3) uses `k`-outer JIT staging into `addr 1` for later A rows; (4) all 16 output reductions are left-linear `chain (0+2)` trees (`0/16` balanced `(2+2)` trees).
- `2026-11-25` `[cited]` `matmul/submissions/best_675.ir` & `best_675.md` (@jurajselep, 2026-09-04):
  Cost **675** (64 `mul`, 48 `add`, 16 `copy`). Introduced selective lifetime splits of `B[0,0]`, `B[0,2]`, `A[0,3]` + dependency-safe scheduling + exact lifetime coloring.
- `2026-11-25` `[cited]` `matmul/submissions/hkkk_ilp_4x4.py` & `hkkk_ilp_4x4.md` (@npow, 2026-09-01):
  Cost **683** (64 `mul`, 48 `add`, 12 `copy`). Clean Python generator formulating exact SSA interval address assignment as a `scipy.optimize.milp` (HiGHS) over `1..nV` addresses, plus output-add deferral (`O[2,1]` delayed by 6 slots drops cost `686 -> 683`).
- `2026-11-25` `[cited]` `matmul/submissions/best_63639.md` & `best_63639.py` (@jurajselep, 2026-09-15, 16x16):
  Demonstrates two techniques NOT fully exploited in `best_667.ir`: (1) multi-hop relay chains (`1 -> 10 -> 4 -> 1`) replacing high-tier rereads with multi-step cheap staging; (2) **neutral (equal-cost) local restaging moves** that free live-interval capacity so global allocation drops total cost; (3) exact rational dual capacity-price certificates for fixed-trace optimality.
- `2026-11-25` `[cited]` `matmul/submissions/best_63290.md` (@jurajselep, 2026-09-18, 16x16):
  Demonstrates **associative rewrites of single-consumer sums** (`((a+b)+c)+d` vs `(a+b)+(c+d)` or operand swaps) changing local lifetimes and storage assignments to save addition read-cost units without changing operation counts.

## External Mathematical Literature (Lower & Upper Bounds)

- `2026-11-25` `[cited]` Hong & Kung (1981), *"I/O Complexity: The Red-Blue Pebble Game"*, STOC 1981; Irony, Toledo & Tiskin (2004), *"Communication lower bounds for distributed-memory matrix multiplication"*, JPDC 64(9):1017-1026:
  In a fast memory (scratchpad) of size $S$, any classical matrix multiplication execution performs at most $O(S^{3/2})$ multiplications per $S$ slow-memory transfers (by Loomis-Whitney inequality $|I \times K \times J| \le \sqrt{|I\times K| \cdot |K\times J| \cdot |I\times J|}$). Under Dally's $\lceil\sqrt{a}\rceil$ cost, exact Abel summation $\lceil\sqrt{a}\rceil = 1 + \sum_{t\ge 1} \mathbf{1}[a > t^2]$ decomposes total cost into the sum of slow-memory reads outside scratchpads of sizes $S = 1, 4, 9, 16, 25, 36, \dots$.
- `2026-11-25` `[cited]` Bilardi & Preparata (1995/1999), *"Horizons of Parallel Computation"* / *"Processor-Time Tradeoffs under Bounded-Speed Message Propagation"*; Ballard, Demmel, Holtz & Schwartz (2011), *"Minimizing Communication in Numerical Linear Algebra"*, Acta Numerica / JACM (also generalizes Hong-Kung to Strassen-like fast algorithms via expansion properties of computation DAGs).
- `2026-11-25` `[cited]` Alder & Strassen (1981), *"On the algorithmic complexity of associative algebras"*, Theor. Comput. Sci. 15:201-211; Bläser (1999, 2001), *"A $\frac{5}{2}n^2$-lower bound for the rank of $n\times n$-matrix multiplication over arbitrary fields"*, FOCS 1999:
  Substitution-method lower bounds on multiplicative complexity $L(M_n(\mathbb{F})) \ge 2n^2 - 1 = 31$ (even for general non-bilinear quadratic circuits over any field, including $\mathbb{F}_2$) and bilinear rank $R(M_4(\mathbb{F})) \ge 34$ (Landsberg-Massarenti / Fawzi et al. $\ge 35$ over $\mathbb{F}_2$).
