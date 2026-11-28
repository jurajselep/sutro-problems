"""Cross two surviving early slot moves with tail slot moves."""
from collections import Counter
import random
import time

from flow import parser, solve
from pilot import WORK


def main():
    panel = ",".join(map(str,range(16)))
    hot = [(39,42), (48,50)]
    tails = [(g, d) for g in (66,70,73,76,78,81,84,87,89)
             for d in range(g-2,min(89,g+2)+1) if d != g]
    domains = [(u,v) for u in hot for v in tails if u[1] != v[0] and v[1] != u[0]]
    random.Random(329).shuffle(domains)
    domains.insert(0, tuple(hot))
    counter = Counter()
    deadline = time.monotonic()+64
    for shifts in domains:
        if time.monotonic() > deadline:
            break
        opts = parser().parse_args(["--panel",panel,"--target","664","--tight",
                                    "--relax","--seconds","4",
                                    "--output",str(WORK/"hotspots-best.ir")])
        opts.shift = shifts
        try:
            status, _ = solve(opts)
        except AssertionError:
            counter["not an original slot"] += 1
            continue
        counter["LP",status] += 1
        if status != 0:
            continue
        opts.relax = False
        opts.highs = True
        status, score = solve(opts)
        counter["MIP",status] += 1
        if status == "witness":
            break
    print("totals",counter,flush=True)


if __name__ == "__main__":
    main()
