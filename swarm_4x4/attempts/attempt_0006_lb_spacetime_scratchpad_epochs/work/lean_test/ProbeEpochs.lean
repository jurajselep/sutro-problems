-- Compute exact multi-epoch space-time bound using f(m) + QZeroReads >= 32 - S!
def fCap (m : Nat) : Nat :=
  if m == 0 then 0
  else if m == 1 then 8
  else if m == 2 then 12
  else if m ≤ 4 then 16
  else if m ≤ 6 then 20
  else if m ≤ 9 then 24
  else if m ≤ 12 then 28
  else 32

-- Wait: be 100% careful about what t_k is!
-- Suppose we order the 16 outputs C_r by their FIRST time t_r in p.ops where ANY cell in mem has Q_wedge(v) = C_r?
-- Wait: what if before t_k, some linear combination of C_{k+1}..C_{16} was created?
-- Better: order p.outputs[0..15] by their LAST WRITE time w_(1) < w_(2) < ... < w_(16) in p.ops!
-- Let's check! If we cut right after w_(k):
-- 1) Prefix ops[0 .. w_(k)] starts from initMem (Q_wedge = 0) and has produced C_(1), ..., C_(k) in mem!
--    Since C_(1), ..., C_(k) are k linearly independent elements of C, and ALL cells in mem after Prefix
--    have Q_wedge in Λ²(U_prefix) where dim(U_prefix) <= S + R_1, we MUST have:
--    S + R_1 >= fCap(k), so R_1 >= fCap(k) - S!
--    EVEN BETTER: In Prefix, ONLY QZeroReads > S are needed to span U_prefix?!
--    WAIT A SECOND! Check if U_prefix ONLY needs InitReads > S (which are in QZeroReads > S):
--    YES!! Because as we ALREADY proved, U_prefix is spanned by initMem[1..S] PLUS InitReads > S in Prefix!
--    So L_1 (QZeroReads > S in Prefix) ALREADY satisfies S + L_1 >= fCap(k), i.e., L_1 >= fCap(k) - S!!
-- 2) Suffix ops[w_(k)+1 .. end]: all remaining (16 - k) outputs C_(k+1)..C_(16) are WRITTEN during Suffix!
--    In Suffix, suppose there are L_2 reads in QZeroReads > S and Q_2 reads in QNonZeroReads > S!
--    WAIT A SECOND! In Suffix, what is dim(W_2) and dim(U_2)?
--    - W_2 is spanned by Q_wedge of mem[1..S] at w_(k) (at most S cells!) PLUS Q_wedge of slow reads > S in Suffix!
--      Wait: a QZeroRead > S has Q_wedge = 0!! So it adds ZERO to W_2!!
--      ONLY QNonZeroReads > S (Q_2 of them!) add to W_2!! Thus dim(W_2) <= S + Q_2!!
--    - U_2 is spanned by L_F2 of mem[1..S] at w_(k) (at most S cells!) PLUS L_F2 of ALL slow reads > S in Suffix
--      (both L_2 and Q_2, since a mixed cell L + Q read from > S could have L_F2 != 0): thus dim(U_2) <= S + L_2 + Q_2!
--    Therefore, m_2 := (16 - k) - (S + Q_2) satisfies:
--      S + L_2 + Q_2 >= fCap((16 - k) - (S + Q_2))!

-- AND WE CAN CHAIN MULTIPLE CUTS 0 = k_0 < k_1 < k_2 < ... < k_E = 16!!
-- In Epoch e = (w_(k_{e-1}), w_(k_e)] (producing c_e = k_e - k_{e-1} outputs):
--   - Epoch 1 (k_0 = 0 -> k_1): L_1 >= fCap(k_1) - S!
--   - Each Epoch e >= 2 (producing c_e outputs, with L_e QZeroReads > S and Q_e QNonZeroReads > S):
--     S + L_e + Q_e >= fCap(c_e - (S + Q_e))!
--   - PLUS across the ENTIRE program: sum_e L_e >= 32 - S (total QZeroReads > S >= InitReads > S >= 32 - S)!!

def epochMinCost (S c : Nat) (q : Nat) : Nat :=
  -- returns minimum (L_e + Q_e) for an epoch e >= 2 given Q_e = q, i.e. L_e >= fCap(c - (S + q)) - S - q
  let m := c - (S + q)
  let reqU := fCap m
  let minL := if reqU > S + q then reqU - (S + q) else 0
  minL + q

#eval show IO Unit from do
  for S in [1, 4, 9, 16, 25] do
    -- DP over cuts! State: (k, total_L_so_far_lb? Wait: we want min over all valid (L_1..L_E, Q_1..Q_E) of sum (L_e + Q_e)
    -- subject to sum L_e >= 32 - S AND for each epoch e >= 2, L_e >= max(0, fCap(c_e - S - Q_e) - S - Q_e),
    -- and for epoch 1, L_1 >= max(0, fCap(c_1) - S)!
    -- Wait: for fixed cuts k_1 < k_2 < ... < k_E = 16, the adversary chooses (L_e, Q_e) to MINIMIZE sum (L_e + Q_e)
    -- subject to sum L_e >= 32 - S and the per-epoch constraints!
    -- Notice: we want MAX over cuts (k_1, ..., k_E) of MIN over adversary's (L_e, Q_e)!
    let mut bestForS := 32 - S
    let mut bestCuts : List Nat := [16]
    -- Enumerate all subsets of {1..15} (2^15 = 32768 cut sets!) — wait: just test 2-epoch and 3-epoch and 4-epoch cuts first!
    for k1 in List.range 16 do
      if k1 >= 1 then
        -- 2-epoch cut [k1, 16]:
        let l1Min := fCap k1 - S
        let c2 := 16 - k1
        let mut advMin2 := 9999
        for q2 in List.range 40 do
          let reqU2 := fCap (c2 - (S + q2))
          let l2Min := reqU2 - (S + q2)
          let totL := Nat.max (32 - S) (l1Min + l2Min)
          let tot := totL + q2
          if tot < advMin2 then advMin2 := tot
        if advMin2 > bestForS then
          bestForS := advMin2
          bestCuts := [k1, 16]
        -- 3-epoch cut [k1, k2, 16]:
        for k2 in List.range 16 do
          if k2 > k1 then
            let c2' := k2 - k1
            let c3' := 16 - k2
            let mut advMin3 := 9999
            for q2 in List.range 25 do
              for q3 in List.range 25 do
                let l2Min := fCap (c2' - (S + q2)) - (S + q2)
                let l3Min := fCap (c3' - (S + q3)) - (S + q3)
                let totL := Nat.max (32 - S) (l1Min + l2Min + l3Min)
                let tot := totL + q2 + q3
                if tot < advMin3 then advMin3 := tot
            if advMin3 > bestForS then
              bestForS := advMin3
              bestCuts := [k1, k2, 16]
    IO.println s!"S={S}: best 2/3-epoch LB = {bestForS} (vs 32-S = {32 - S}), cuts = {bestCuts}"
