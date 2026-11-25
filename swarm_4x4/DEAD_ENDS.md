# Dead Ends (`DEAD_ENDS.md`)

**Format rule:** `<date> | <idea> | implementation tried: <exact build> | result: <number vs control> | conditions: <base, cases> | still open: <variants NOT tested>`
Never write blanket refutations ("X does not work"); record only the exact implementation and its measured number.

---

2026-11-25 | Global Winograd 48-mul quadratic circuit | implementation tried: `probe_nonclassical.py` (`build_winograd_48_trace`, 48 mul + 120 add/sub = 168 ops) with exact HiGHS MILP address assignment | result: 1226 vs 667 (+559 worse) | conditions: 4x4 v0, no extra copies | still open: none for full-matrix Winograd (op-count floor 168*3 = 504 before tier pressure already exceeds classical 112*3 = 336)
2026-11-25 | Global 1-level Winograd-Strassen 56-mul circuit | implementation tried: `probe_nonclassical.py` (`build_strassen_1level_56mul_trace`, 56 mul + 88 add/sub = 144 ops) with exact HiGHS MILP address assignment | result: 1244 vs 667 (+577 worse) | conditions: 2x2 blocks with classical 2x2 leaves | still open: none for global Strassen
2026-11-25 | Re-allocating addresses on `best_667.ir` fixed SSA trace | implementation tried: exact HiGHS MILP (`mip_rel_gap=0`) over addresses 1..49 on `best_667.ir`'s 164 SSA intervals | result: 667 vs 667 (0 gain, proved optimal in 1 node) | conditions: fixed op order, fixed reduction chains, fixed 20 copies | still open: changing reduction trees, contraction order, topological schedule, or copy/relay graph

