"""Exhaust decoder offsets at eight staging seams of the parity model."""
from concurrent.futures import ProcessPoolExecutor
from collections import Counter
from itertools import product
import argparse

from audit import round_trip
from stages import BORN, OWNER, WORK, build, candidates

SEAMS = {(17, 18), (18, 19), (19, 23), (23, 5), (15, 30),
         (11, 15), (31, 7), (7, 11)}


def options():
    unique = {}
    for case in candidates(2, late_only=False):
        route, gap, _, _, anchor = case
        (u, first_reads), (v, second_reads) = route
        seam = OWNER[u], OWNER[v]
        if seam not in SEAMS:
            continue
        first = first_reads[0]
        second = second_reads[0]
        first_slots = range(max(first - 4, gap, BORN[anchor]+1), first+1)
        second_slots = range(second-4, second+1)
        for slots in product(first_slots, second_slots):
            if slots[0] >= slots[1]:
                continue
            program = build(case, decoder_slots=slots)
            unique.setdefault(tuple(program.ops), (seam, case, slots))
    return tuple(unique.values())


def scan(jobs):
    return [(seam, case, slots, *round_trip(build(case, decoder_slots=slots), 674))
            for seam, case, slots in jobs]


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    jobs = options()
    print("menu", len(jobs), flush=True)
    histogram = Counter()
    min_by_seam = {}
    best = 675
    unresolved = 0
    batches = [jobs[i:i+32] for i in range(0, len(jobs), 32)]
    with ProcessPoolExecutor(args.workers) as pool:
        for results in pool.map(scan, batches):
            for seam, case, slots, bound, witness, closed in results:
                histogram[seam] += 1
                min_by_seam[seam] = min(min_by_seam.get(seam, bound), bound)
                unresolved += not closed
                if witness is not None and witness[0] < best:
                    score, ir, exact = witness
                    (WORK/"retime.ir").write_text(ir)
                    best = score
                    print("best", score, seam, case, slots, exact, flush=True)
    print("done", sorted(histogram.items()), "bounds", sorted(min_by_seam.items()),
          "best", best, "unresolved", unresolved, flush=True)


if __name__ == "__main__":
    main()
