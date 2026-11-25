# Measured Gap Table (`GAPS.md`)

**Date:** 2026-11-25  
**Current Interval:** `[LB = 187, UB = 667]` (total interval gap = `480`, snapshot `snap_0003_7bf91daf_8033762e`)

## Part 1: Upper Bound (`UB`) Stage Breakdown on `best_667.ir` (Score = `667`)

Every instruction/exit read in `best_667.ir` (64 `mul`, 48 `add`, 20 `copy`, 16 `exit`, 260 total reads, max address `37`):

| Stage | Current Cost (`best_667`) | Measured / Combinatorial Floor | Stage Gap | Mechanism Where Slack Lives |
| --- | ---: | ---: | ---: | --- |
| Fixed-SSA Address Coloring | `667` | `667` (HiGHS exact MILP) | `0` | Coloring is already exact for `best_667`'s fixed SSA trace; gains require changing trace/trees/copies/order |
| `mul` operand reads (128 reads) | `319` (`2.492`/read) | `~256` (if 64 at tier 1 + 64 at tier 3) | `~63` | 12 A-values & 6 B-values staged; remaining un-staged reads hit tiers 3–5; 2x2 micro-tiling & B-relay chains open |
| `add` operand reads (96 reads) | `178` (`1.854`/read) | `144` (`48 × (1+2)` distinct-src floor) | `34` | `best_667` uses `16/16` left-linear chains (`0/16` `(2+2)` balanced trees!); parked partial sums reread at tiers 3–5 |
| `copy` source reads (20 reads) | `102` (`5.100`/read) | `~75` (if fewer/cheaper splits) | `~27` | 1 read spills to addr `37` (tier 7, cost 7, peak live = 37 vs tier-6 cap 36!); multi-hop relays barely explored |
| `exit` output reads (16 reads) | `68` (`4.250`/read) | `50` (addrs `1..16` packed) | `18` | Early-completed row-0/row-1 outputs sit in tiers 5–6 (`34,35,36,29,27,26,17,18`) until exit |

## Part 2: Lower Bound (`LB`) Exact Abel Tier Decomposition (`cost = ∑_{t≥0} R_{>t²}`)

Because `addrCost(a) = ⌈√a⌉ = 1 + ∑_{t≥1} 1[a > t²]`, ANY valid program's cost equals the sum of reads outside fast scratchpads of sizes `0, 1, 4, 9, 16, 25, 36`:

| Tier Term | Scratchpad Excluded | `best_667` Actual | Current Lean Proved | Gap to `best_667` | Realistic Provable Target in Lean 4 |
| --- | --- | ---: | ---: | ---: | --- |
| `R_{>0}` | Total reads (`ops + 16 exit`) | `260` | `0` | `260` | `180–230` (via `mul` rank/substitution + `add` combination + `16` exit) |
| `R_{>1}` | Outside `addr 1` (1 cell) | `182` | `0` | `182` | `95–135` (`s1 ≠ s2` under GF(2) multilinear map forces ≥1 read >1 per productive binary op + 15 exit + 31 input first-reads) |
| `R_{>4}` | Outside `1..4` (4 cells) | `104` | `0` | `104` | `40–80` (28 input first-reads >4 + 12 exit >4 + Hong-Kung/epoch scratchpad-4 misses) |
| `R_{>9}` | Outside `1..9` (9 cells) | `67` | `0` | `67` | `30–55` (23 input first-reads >9 + 7 exit >9 + scratchpad-9 misses) |
| `R_{>16}` | Outside `1..16` (16 cells) | `38` | `0` | `38` | `16–32` (16 input first-reads >16 + live-cut overflow >16) |
| `R_{>25}` | Outside `1..25` (25 cells) | `15` | `0` | `15` | `7–14` (7 input first-reads >25 + early live-cut overflow >25) |
| `R_{>36}` | Outside `1..36` (36 cells) | `1` | `0` | `1` | `0` |
| **Total** | **`Program.cost`** | **`667`** | **`0`** | **`667`** | **`368–546` unconditional in Lean 4** |
