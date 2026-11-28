RESULT       Best canonical scores were 664, 665, 665 for the incumbent, A-leg and B-leg families, respectively. The incumbent is retained.
CHANGE       Native compound search starts from frozen 664 and the 665 adjoint programs from attempts 353 and 543. Their orders differ at 29–34 product positions and their capture cuts differ for 23–29 products. The orders remain distinct under tensor-axis and coordinate permutations.
             Mode 4 couples a semantic block shift with restaging. Mode 5 targets both operand routes of one multiplication. Mode 6 mixes both compounds and restarts from a pool of structurally distinct near-best schedules. These whole-program trajectories use a new neighborhood relative to attempt 621’s archive joins.
CHECKS       Columns are run, seed, sector, elapsed s, attempted moves, repeated proposal states, unique screens/s, native full symbolic checks and canonical best including exact allocation of sampled finalists.
             pilot 658 a-adjoint 5.001 1231834 13837 169743 173 665
             pilot 658 b-adjoint 5.004 1245689 13289 171762 165 665
             pilot 658 incumbent 5.005 1197436 13334 164984 156 664
             matched 65801 a-adjoint 55.003 8171355 89247 102263 342 665
             matched 65801 b-adjoint 55.002 10586638 112976 132312 382 665
             matched 65801 incumbent 55.004 10315938 114803 129710 352 664
             route 65802 a-adjoint 80.003 10872504 388359 86982 349 665
             route 65802 b-adjoint 80.001 15298764 557013 122236 386 665
             route 65802 incumbent 80.008 15689060 584781 125104 386 664
             restart 65803 a-adjoint 40.005 5767899 194547 94607 1100 665
             restart 65803 b-adjoint 40.003 6463633 216260 105974 2096 665
             restart 65803 incumbent 40.006 6631781 229820 108517 2096 664
             13 locked Python scorer/fuzzer invocations took 0.562 s total. Exact eight-tier allocation ran 125 distinct file checks (125 OPTIMAL) in 38.356 solver-call wall seconds.
             Exact allocation saved one read-cost unit on 31 traces and two on 15.
             Cached Lean replay on a changed 664 incumbent-sector trace gave 450–664 and axioms_ok=true in 5.20 s. Native builds took 2.59, 3.44 and 8.42 s for modes 4, 5 and 6 respectively.
             work/run_metrics.tsv records valid screens, accepted repeats where measured, repacks and native full checks. Pilot and matched use physical fingerprints. Route and restart use SSA routes and address tiers modulo same-tier cell permutations.
DID NOT WORK The first launcher omitted the sector argument and exited 2. The first Lean overlay lacked module links. An initial linked cache gave LB 423, and replay with the frozen attempt 617 cache gave LB 450.
             The adjoint minima were 665 for A-leg and 665 for B-leg. The best changed incumbent-sector schedule tied 664.
RISKS        Bounded stochastic runs and fixed-trace eight-tier allocation give empirical minima. Repeat counts use per-run 64-bit fingerprints before repack. CPU threads 8 and 9 share a core and overlapped for part of the matched and route batches.
NEXT LEVER   Jointly retime the consumer packets of both input replicas around one shared multiplication, retaining their relative order within each packet.
