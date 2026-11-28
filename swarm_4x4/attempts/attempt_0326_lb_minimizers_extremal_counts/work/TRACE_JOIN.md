# Same-trace join at snapshot 196

The baseline and attempts 0309, 0310, 0311, and 0314 all carry the same IR hash
`adeae94f80fefe06569ae4fab6f187283e6be8f0e4a3e3c9e145a0d144dac979`.
The recursive patches `peer-*.diff` compare each complete source tree against
the frozen baseline. All differences are the reported new files and imports.

The primary parents are 0311 and 0314. The join passes the output of
`runOps birth c recovery` directly as the cut state. The read count is
`countGt S (allSrcs ((early ++ recovery) ++ post) ++ outs)`, preserving
duplicated operand slots and final exits. Recovery uses `lOfPoly`;
retention uses one off-diagonal entry of `qOfPoly`. A general retained
value may carry both. The extra retention charge excludes that one initial
address from the recovery cover only when its linear part already belongs
to the cheap span. The retained quadratic read and the remaining recovery
sources then have different addresses within the same interval.

The additional sources from 0309 and 0310 both use the exact ordered physical
wedge list. The zero- and repeated-slot lemmas from 0309 use the same
`CharacterRows.Row` as 0310. The full-output `ParitySupport.Tagged` record
uses a different coefficient type, and no identification of arbitrary
tag witnesses is required for the primary join. The 0309 rank-major
hypothesis concerns adjacency rank after parity cancellation, while the
existing active-support major and near predicates concern raw size.
The 0309 program-level exclusion of its rank-major subcase is outside
Lean, and it applies to the (36,51) family. The 0310 common-near-mask census
leaves 15 configurations in row 173's (37,48,0) family, the same number as
its prior filter. Its experimental leaf-visibility filter also leaves 15.

The integer model reuses the 0312 projected frontier and entrance ledger.
The typed retry distinguishes prefix nonmultiplication reads from
multiplication reads, and requires a fresh producer's selected operand and
later result use to have appropriate suffix read classes. It still admits
row 173 in both branches with zero recovery rank. Positive-rank variants
are conditional on common recovery targets and a single lifetime witness.

The 694 control in `retained_origin_and_linear_recovery.ir` replays both
proof hypotheses on one cut. Its purely quadratic origin at address 60
and rank-one recovery from address 63 use distinct prefix slots. The joined
bound on its reads above 25 equals the observed 23. This control verifies
the occurrence accounting on an actual program.
