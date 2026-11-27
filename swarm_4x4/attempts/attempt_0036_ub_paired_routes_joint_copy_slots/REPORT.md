RESULT: Best verified cost is 667. No strict improvement in 5,549 completed cutoff trials.
CHANGE: work/panel.py enumerates paired product orders and reduction timings and jointly solves input-copy plans and exact seven-tier address allocation for each order. It starts from attempt 0029’s C[0,1]/C[0,2] shared-A[0,3] panel, opening tree tie, and final-row tie.
CHANGE: The new choices include any panel arithmetic gap, either side of an existing copy, serial relays, and whole-trace gaps on the focused movable inputs. Costs include all instruction and exit reads. Rational dual certificates exclude 666 for the trials marked dual.
CHECKS: Exact fixed-trace allocation reproduced 667. The canonical exact scorer accepted every materialized witness. 11 emitted IRs passed the separate 40-run poisoned-buffer check and cached Lean kernel compilation with only propext, Classical.choice, and Quot.sound. See work/verify_all.log.
CHECKS: Fresh work/witness_within_first10.ir ties 667 with copy/mul/add/exit costs 101/320/178/68 versus 102/319/178/68 on the frozen incumbent. The 667 candidate SHA-256 is 7bf91dafc04584b6ce8f4d4d5e4de917ea426e47d84b413b8a068f78e143d7a3.
DID NOT WORK: opening completed 1100 trials (dual=1100); minimum recorded rational bound 666.5.
DID NOT WORK: target completed 32 trials (dual=32); minimum recorded rational bound 666.5.
DID NOT WORK: near_shared completed 1200 trials (dual=1200); minimum recorded rational bound 667.0.
DID NOT WORK: near_last completed 1500 trials (dual=1500); minimum recorded rational bound 666.5.
DID NOT WORK: within_first completed 743 trials (dual=743); minimum recorded rational bound 666.5.
DID NOT WORK: bridge2 completed 497 trials (dual=497); minimum recorded rational bound 667.0.
DID NOT WORK: release_shared completed 196 trials (dual=196); minimum recorded rational bound 667.0.
DID NOT WORK: deep completed 169 trials (dual=169); minimum recorded rational bound 666.5.
DID NOT WORK: measured completed 35 trials (dual=32, lp_1=3); minimum recorded rational bound 667.0.
DID NOT WORK: fullgap completed 19 trials (dual=19); minimum recorded rational bound 666.5.
DID NOT WORK: coalesce completed 36 trials (dual=36); minimum recorded rational bound 666.5.
DID NOT WORK: transplant completed 12 trials (dual=12); minimum recorded rational bound 666.5.
DID NOT WORK: copy_trade completed 10 trials (dual=10); minimum recorded rational bound 667.0.
RISKS: The totals count completed trials, including replays with richer copy models. The bounds apply only to the enumerated orders, routes, and seven address tiers. LP timeouts and unfinished forked-capture trials establish no bound.
NEXT LEVER: Jointly retime the row-1/row-2 shared-B capture pair around the adjacent B[3,0] and B[3,3] staging cuts, with both copy orders enabled.
