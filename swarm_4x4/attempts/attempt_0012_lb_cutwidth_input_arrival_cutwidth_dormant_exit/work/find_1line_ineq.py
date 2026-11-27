# Find a super-simple linear lower bound on c(ua, ub) + 8*cl(ua, ub) (or case split on dr, dc)
# that proves u in {12, 13} -> S=4 >= 48 and S=1 >= 57 via pure `omega`!

def p_contrib(ua, ub):
    if ua == 0 and ub == 0: return 0, 1
    elif ua > 0 and ub == 0: return ua + 4, 0
    elif ua == 0 and ub > 0: return ub + 4, 0
    else: return 8, 0

# Look! On EVERY panel k (0 <= ua <= 4, 0 <= ub <= 4):
# Notice:
#   3 * (c + 8*cl) >= 2 * (ua + ub) + 12  ALWAYS?!
# Check:
for ua in range(5):
    for ub in range(5):
        c, cl = p_contrib(ua, ub)
        lhs = c + 8 * cl
        # Wait: at (4, 4), lhs = 8, ua + ub = 8!
        # Why can't ALL panels be (4, 4) when u in {12, 13}? Because sum(ua + ub) = u in {12, 13} <= 13, NOT 32!!
        #AHA!! Look at `c + 8*cl` as a function of `s = ua + ub` (`0..8`) AND `(ua <= dr, ub <= dc)`:
        pass

# Check what piecewise linear function f(dr, dc, s) <= min_{ua+ub=s, ua<=dr, ub<=dc} (c + 8*cl) works!
# Even simpler: check `2 * (c + 8*cl) >= ua + ub + 8`?!
# Test `2 * (c + 8*cl) >= ua + ub + 8` for ALL 0 <= ua <= 4, 0 <= ub <= 4!!
ok_all = True
for ua in range(5):
    for ub in range(5):
        c, cl = p_contrib(ua, ub)
        if 2 * (c + 8 * cl) < ua + ub + 8:
            print("FAIL:", ua, ub, c, cl)
            ok_all = False
print("2*(c + 8*cl) >= ua + ub + 8 holds for ALL ua, ub in 0..4:", ok_all)

# WAIT A SECOND!! IF `2 * Bp >= u + 32` HOLDS FOR ALL `u >= 9` (`Bp >= ceil((u + 32)/2)`):
#At u = 12: Bp >= 22 -> (28 - 12) + (22 - 4) + 12 = 16 + 18 + 12 = 46 (when eo = 0; only short by 2!)
# Why was Bp >= 24 at u=12 when eo=0?!
# Check `c + 8*cl >= 6` WHENEVER `ua + ub != 1`?!
for ua in range(5):
    for ub in range(5):
        c, cl = p_contrib(ua, ub)
        print(f"({ua},{ub}) -> {c + 8*cl}", end="  ")
    print()
