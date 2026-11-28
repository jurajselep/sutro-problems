RESULT  PhysicalFrontierCuts.physical_cuts and program_cuts prove all three finite frontier cuts on one actual program tagging, in the same N, B, H and U used by the contracted degree profile. Let F be the actual total near failures from attempt 187.

CHANGE  With two high characters, 224 ≤ 7N+4F. With three, 32 ≤ N+F. With four, either 32 ≤ N+F or, if B=0 and U=0, 320 ≤ 4(D−N)+9N. The four-high weighted case builds lists of actual singletons and degree-two tag pairs and proves their rank demand from the program's expansion. Zero-tag leaves are included and contribute no visibility.

CHANGE  The generalized annihilator_budget theorem applies to any family of A nonzero characters annihilating compatible tags. If each incompatible tag hits at most K, then 32A ≤ AN+KF. Each number refers to this same tagged program, with N counting each physical direction of degree at least two once.

CHECKS  All three new modules compiled using pinned Lean with the completed eight-page catalogue. Twelve axiom audits use only propext, Classical.choice and Quot.sound. The independent Rust enumeration covered 1,925 high sets. Fifteen four-high sets required the ten-character weighted alternative. Independent verification on 800 valid integer programs included 2 two-high, 39 three-high and 69 four-high programs. Run the Rust check via rustc -O work/replay.rs -o /tmp/sutro-191-replay and run python3 work/physical_replay.py for the integer programs.

DID NOT WORK  A single annihilator is not guaranteed when there are four high characters. Exactly 15 of 1,365 four-high sets lack one; the weighted rank cut covers them. The physical replay exercises the annihilator counts; the weighted alternative on a zero-branch, no-near input is established by the universal Lean theorem.

RISKS  This helper becomes a certified cost improvement only when composed with a total-cost theorem and accepted by the independent gate. work/check.sh is a full source rebuild recipe and work/source_sha256.txt identifies the inputs.

NEXT LEVER  Apply physical_cuts to the candidate enumerating the five remaining cost-447 groups. At cost 448 inspect which of the 21 surviving rows can be removed by sharpening the 34-active failure budget.
