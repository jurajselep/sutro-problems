# Same-trace check

All four peer comparisons use the full Proofs source tree in frozen snapshot
0196. The recursive diffs are in 0486.diff, 0487.diff, 0488.diff and 0490.diff.
LowerBound imports were compared separately and appended to those files. All
four peer IRs and the snapshot IR match the dispatch IR byte for byte.

| Constraint | Physical definition and connection |
| --- | --- |
| Mixed supply | (P) is the length of collectEssMulWedgesExact from the zipped symbolic inputs, p.ops and p.outputs. (D) is distinctCount on those exact pairs. Its supply is four plus the pure MUL reads above four and every pure non-MUL read, with cancellation reads as a separate counter. The clean count comes from CleanBasis; the frequent count comes from UntouchedRank. The proof keeps those counts distinct. |
| Endpoint cut | Cap448FamilyGraph uses an ordered tagging with the exact collected operand pairs and the same distinct endpoint count. AllLeafFailures.high and .near use raw active sizes at least 34 and exactly 33 respectively, with the zero character excluded. They do not refer to adjacency rank. The two-major cut lowers the maximum visit count on these same rows. |
| Head transport | The budget is opsReadsAbove 25 plus exitReadsAbove 25. The weighted endpoint proof fixes this sum at ten under p.cost ≤ 448. HeadEviction requires the actual pre/head/tail split of p.ops, the suffix run, a rank-loss separator, and full-coordinate span membership. These hypotheses remain about the same p and cannot be inferred from the fourteen counters. |
| Sliced cuts | The theorem splits p.ops at permanent writes with prefix/middle memories from runOps, and charges traceCount isQZero S init p.ops over three disjoint intervals. The archive check holds the same physical ports, last writers and output order fixed when computing both sides. It does not require the first rank-loss boundary to be a permanent-write boundary. |

The source-level join excludes the three families (36,0,51), (36,1,52) and
(40,2,44) with mixed supply, then applies the stronger two-major inequality
to the remaining physical graph. The retained profiles in order of
(P, frequent, D, branch excess, zero-tag leaves, major, near) are

- (37,0,48,0,0,4,0)
- (38,0,46,0,0,3,1)
- (38,0,46,0,0,3,2)
- (38,0,46,0,0,4,0)

The Z3 witnesses in join.json assign aggregate counts and do not construct
valid programs. The tested permanent-write histories in sliced_join.json are
fixed histories. Charging physical component slots to the same mixed supply
would exclude all residual profiles, but the trace-to-component ledger is
still required for a score theorem.
