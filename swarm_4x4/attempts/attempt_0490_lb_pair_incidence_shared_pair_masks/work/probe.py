"""Check the low-near arithmetic and disclose the tight two-near control."""
for branch in range(4, 6):
    for near in range(3):
        if near + 2 * branch > 10:
            continue
        nonleaves = 36 - branch
        failure_cap = (2 + branch) * near
        cut_cap = 6 * nonleaves + branch - 2 + 4 * failure_cap
        print(branch, near, nonleaves, cut_cap, cut_cap < 224)
