RESULT Binary three-by-three field-product block ranks reject 3 of 7 archived rank-feasible graphs. All three also fail the scalar spectral bound, so the probe adds no archive exclusion. The universal lower bound remains 448.
CHANGE work/block_probe.py constructs a single binary block matrix from nine selectors of the same tagged graph. A common physical compression to target rank 32 gives the upper bound 32 + 6(D−32).
CHECKS Exhausted 15 relative field scalings per graph. The classical control attains 32/32. The three block failures attain 128/116, 128/116 and 104/80. Exact ranks are in work/block_results.json.
DID NOT WORK The truncated block gives no new rejection on this archive. Three 36-product controls fail the full scalar spectral bound but pass truncation. The target-aligned spread passes both at 80/80 and 20/24.
RISKS The compression argument is mathematical and the seven archived graphs are relaxed controls.
NEXT LEVER Refine the block rank upper bound using the shared kernel across the three coordinate copies.
FOLLOW-UP Separate split-spread search found a 40-product, 41-direction graph with binary rank at least 32 at every selector and scalar rank 26/26, but truncated rank 92/86. The witness is a relaxation control outside the archived cap-448 families.
