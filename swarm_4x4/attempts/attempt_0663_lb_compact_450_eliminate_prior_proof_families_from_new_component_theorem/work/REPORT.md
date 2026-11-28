RESULT       A clean locked evaluator run proves the same 450 bound with 25,817 source lines, 175,028 compressed bytes and 91.32 seconds. The accepted proof has 49,523 lines and 305,140 compressed bytes.
CHANGE       Reduced the public lower-bound entry to its used theorem. Traced 3,023 local kernel declarations and found no dependency on the historical cap-448 case tables. Bypassed those imports at Floor449Tiers and eliminated two unused namespace openings.
CHECKS       Both builds returned lower 450, upper 664 and only allowed axioms. The entry-only version had 63 modules, 35,583 lines and 119.25 s clean wall. The final proof has 52 transitive modules, including the locked spec. Both measurements used evaluator v1.0.0.
DID NOT WORK Changing the proof entry alone carried an unused historical arithmetic tree and took nearly the full 120-second limit.
RISKS        Timing is one fresh build per variant. The numerical bound is unchanged.
NEXT LEVER   Apply the same import cuts to the stronger 451 and potential 452 proofs before full certification.
