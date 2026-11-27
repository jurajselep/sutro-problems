# Measured Gap Table (`GAPS.md`)

**Date:** 2026-11-27  
**Current Interval:** `[LB = 378, UB = 667]` (total interval gap = `289`, `56.67%` of `[0, 667]` closed from below; pure-kernel Lean 4 `LB = 378`, exact symbolic `UB = 667`)

## Part 1: Upper Bound (`UB`) Stage Breakdown on `best_667.ir` (Score = `667`)

Every instruction/exit read in `best_667.ir` (64 `mul`, 48 `add`, 20 `copy`, 16 `exit`, 260 total reads, max address `37`):

| Stage | Current Cost (`best_667`) | Measured / Combinatorial Floor | Stage Gap | Mechanism Where Slack Lives |
| --- | ---: | ---: | ---: | --- |
| Fixed-SSA Address Coloring | `667` | `667` (HiGHS exact MILP) | `0` | Coloring is already exact for `best_667`'s fixed SSA trace; gains require changing trace/trees/copies/order |
| `mul` operand reads (128 reads) | `319` (`2.492`/read) | `239` (measured in `attempt_0015` `fam_outer_k`!) | `80` | Dual-staged `k`-outer panels reach `mul=239` & `exit=54`, but trade `+88` on `add` (`266` vs `178`) keeping 16 sums live |
| `add` operand reads (96 reads) | `178` (`1.854`/read) | `144` (`48 × (1+2)` distinct-src floor) | `34` | `best_667` uses `16/16` left-linear chains (`0/16` `(2+2)` balanced trees!); parked partial sums reread at tiers 3–5 |
| `copy` source reads (20 reads) | `102` (`5.100`/read) | `~75` (if fewer/cheaper splits) | `~27` | 1 read spills to addr `37` (tier 7, cost 7, peak live = 37 vs tier-6 cap 36!); multi-hop relays barely explored |
| `exit` output reads (16 reads) | `68` (`4.250`/read) | `50` (addrs `1..16` packed) | `18` | Early-completed row-0/row-1 outputs sit in tiers 5–6 (`34,35,36,29,27,26,17,18`) until exit |

## Part 2: Lower Bound (`LB`) Exact Abel Tier Decomposition (`cost = ∑_{t≥0} R_{>t²}`)

Because `addrCost(a) = ⌈√a⌉ = 1 + ∑_{t≥1} 1[a > t²]`, ANY valid program's cost equals the sum of reads outside fast scratchpads of sizes `0, 1, 4, 9, 16, 25, 36`:

| Tier Term | Scratchpad Excluded | `best_667` Actual | Initial Lean (`302`) | Certified Now (`378`) | Remaining Gap to `best_667` | Key Proved Lean 4 Mechanisms |
| --- | --- | ---: | ---: | ---: | ---: | --- |
| `R_{>0}` | Total reads (`ops + 16 exit`) | `260` | `138` | `167*` | `93` | `M_0 >= 60`, `LowQ_0 + HighQ_0 >= 64` (`CreationCluster`), `Exit_0 >= 16`, `N_0 >= N_4` |
| `R_{>1}` | Outside `addr 1` (1 cell) | `182` | `71` | `104*` | `78` | `M_1 >= 30`, `QNZ_1 >= 32` (`CreationCluster`), `Exit_1 >= 15`, `N_1 >= N_4` |
| `R_{>4}` | Outside `1..4` (4 cells) | `104` | `40` | `47*` | `57` | `4*N_4+M_4 >= 112` (`FourUse`), `3*N_4+M_4+3*QNZ_4 >= 93` (`LoomisWhitney`), `R_{>4} >= 44` (`CutwidthM1`) |
| `R_{>9}` | Outside `1..9` (9 cells) | `67` | `30` | `34` | `33` | `R_{>9} >= 34` (`CutwidthM1`: `m=1` input-arrival + 2-panel `20-(a-2)(b-2)>=16`) |
| `R_{>16}` | Outside `1..16` (16 cells) | `38` | `16` | `20` | `18` | `R_{>16} >= 20` (`CutwidthM1`: `m=1` live-cell cutwidth) |
| `R_{>25}` | Outside `1..25` (25 cells) | `15` | `7` | `7` | `8` | `QZ_{25} >= 7` (`SpaceTime` `32 - S` scratchpad span) |
| `R_{>36}` | Outside `1..36` (36 cells) | `1` | `0` | `0` | `1` | (`best_667` uses 1 Tier-7 spill at `addr 37` to save multi-read Tier 5-6 pressure) |
| **Total** | **`Program.cost`** | **`667`** | **`302`** | **`378`** | **`289`** | **`∀ p, ValidMatmul4x4 p → p.cost ≥ 378` (`*` coupled via `2*N_4 + R_{>4} ≥ 100` -> exact MILP `378`)** |
