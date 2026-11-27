# Test whether pure elementary constraints on (cr, cc, uA[0..3], uB[0..3]) imply:
# 1) u in {1, 2}:
#    S=4  -> (32 - u - 4) + (Bp - 4) + max(0, 12 - cr*cc) >= 44
#    S=9  -> (32 - u - 9) + (Bp - 9) + max(0,  7 - cr*cc) >= 34
#    S=16 -> (32 - u - 16) + (Bp - 16) >= 20
# 2) u in {12, 13}:
#    S=4  -> (32 - u - 4) + (Bp - 4) + max(0, 12 - cr*cc) >= 48
#    S=1  -> (32 - u - 1) + (Bp - 1) + max(0, 15 - cr*cc) >= 57

def p_contrib(ua, ub):
    if ua == 0 and ub == 0:
        return 0, 1  # (u_k + kf_k, is_clean)
    elif ua > 0 and ub == 0:
        return ua + 4, 0
    elif ua == 0 and ub > 0:
        return ub + 4, 0
    else:
        return 8, 0

mfpq_tbl = [0, 8, 16, 16, 16]

# Check over all (cr, cc) in 0..4 and (ua0..3, ub0..3) satisfying:
# 0 <= ua_k <= 4 - cr, sum(ua) >= 4 - cr
# 0 <= ub_k <= 4 - cc, sum(ub) >= 4 - cc
# Wait: how fast is iterating? (5 - cr)^4 * (5 - cc)^4 summed over cr, cc in 0..4:
# sum_{d=0}^4 (d+1)^4 = 1 + 16 + 81 + 256 + 625 = 979!
# 979 * 979 = 958,441 tuples total in Python (< 0.3s)! Let's check!

min_vals = {(u, S): 999 for u in [1, 2, 12, 13] for S in [1, 4, 9, 16]}
witness = {}

valid_a = []
for dr in range(5):
    cr = 4 - dr
    for a0 in range(dr + 1):
        for a1 in range(dr + 1):
            for a2 in range(dr + 1):
                for a3 in range(dr + 1):
                    if a0 + a1 + a2 + a3 >= dr:
                        valid_a.append((cr, (a0, a1, a2, a3), a0 + a1 + a2 + a3))

for cr, ua, sum_a in valid_a:
    for cc, ub, sum_b in valid_a:
        u = sum_a + sum_b
        if u not in (1, 2, 12, 13):
            continue
        tot_ukf = 0
        pcl = 0
        for k in range(4):
            c, cl = p_contrib(ua[k], ub[k])
            tot_ukf += c
            pcl += cl
        Bp = tot_ukf + mfpq_tbl[pcl]
        eo = cr * cc
        for S in [1, 4, 9, 16]:
            val = max(0, 32 - u - S) + max(0, Bp - S) + max(0, max(0, 16 - S) - eo)
            if val < min_vals[(u, S)]:
                min_vals[(u, S)] = val
                witness[(u, S)] = (cr, cc, ua, ub, Bp, pcl, eo)

for (u, S), v in sorted(min_vals.items()):
    print(f"u={u:2d}, S={S:2d}: min={v:2d}  witness={witness[(u, S)]}")
