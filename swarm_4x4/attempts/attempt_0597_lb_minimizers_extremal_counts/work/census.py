#!/usr/bin/env python3
"""Exact natural-number census of the joint cost-449 counter projection."""
from collections import Counter, defaultdict
import json
from pathlib import Path
import subprocess

WORK = Path(__file__).resolve().parent
SWARM = WORK.parents[2]
ATTEMPTS = SWARM / "attempts"
NAMES = "c n0 n1 n4 m4 q4 t0 P q1 e4 r9 r16 r25 d".split()
PROFILE = "P c D B Z high near".split()
OLD = (38, 0, 46, 0, 0, 3, 2)


def native_rows():
    out = subprocess.check_output([
        SWARM / "scripts/extremal-scan", "joint-reserve", "cases", "449",
        "--small-product-visibility",
    ], text=True)
    rows = [tuple(map(int, line.split())) for line in out.splitlines()]
    assert len(rows) == len(set(rows))
    return sorted(row for row in rows if row[11:13] == (20, 10))


def supply_lifts(row):
    c, n0, n1, n4, m, q, t, p, q1, e, r, _, _, d = row
    # Exact tier-1 multiplication reads recovered from the shallow equality.
    m1 = 388 - (n1+n4+m+q+t+q1+e+r)
    h = incidence(c, p)
    if not (p <= m1 and m <= m1 and m1+n1+q1 <= t
            and n4 <= n1 <= n0 and q <= q1 and m1 <= t-n0-q1):
        return
    # D bounds are exactly the four physical covers in Floor449Census.Counts,
    # the same-cover incidence lower bound, and the program-level range.
    low = max(40, h-2*p)
    high = min(70, 2*p, n1+m+d+4, c+n1+r+d-22,
               (n0+m+2*d+36)//2, (c+n0+r+2*d+10)//2)
    supply = 4+m+n0
    for directions in range(low, high+1):
        occupancy = 4*directions+8*p
        for clean in range((occupancy-480)//5+1):
            if (p <= 38 or 4*p < 152+3*clean+(clean+3)//4) and occupancy < 485+5*clean:
                continue
            for mix in range(clean+2*(supply+d)-32-2*directions+1):
                if 32+2*directions+mix <= clean+2*(supply+(1 << mix)-1):
                    yield directions, clean, mix, m1


def address_lifts(row, directions, m1):
    # All addresses <=25 appear. At >25 every read has its own address,
    # so the room for outputs above 25 is limited by the seven mandatory
    # first input reads there (in fact at least 7-c are non-MUL).
    c, n0, n1, n4, m4, q4, t, p, q1, e4, r9, r16, r25, d = row
    h = incidence(c, p)
    # Direct forms of SmallProductTierCovers.at_tier and creation_reserve,
    # CopyCharge.paired_cover and CheapScan.combined_cover.
    def covers(s, m):
        return (2*h <= n0+m+32+s+2*d+4*p
                and h <= s+m+n1+d+2*p
                and 32+2*h <= c+2*(s+m+n0+d)+4*p
                and 96+2*h <= c+t+n0+2*(m+s)+2*p
                and 32+2*h <= t+m+s+2*p
                and (33+2*h <= t+m+s+2*p or 2*h <= n0+m+32+s+4*p)
                and directions <= s+m+n1+d
                and 2*directions <= n0+m+2*d+32+s)
    if not covers(1, m1) or not covers(4, m4) or 4*n1+m1 < 124 or 4*n4+m4 < 112 or 4*n0 < 128-(t-n0-max(64,p+32+d,q1)) or e4 > 15:
        return

    def at(s, total, parent, spill):
        nmax, mmax, qmax, emax = parent
        for e in range(max(0, emax-(s-{9:4,16:9,25:16}[s])), min(emax,total)+1):
            if s == 25 and e > 3:
                continue
            # Each direct product-only input needs four reads at one address.
            # The entire band has fewer than three duplicate occurrences at
            # 16/25, so all original inputs there pay a non-MUL pure read.
            distinct = 35-s
            duplicates = total-distinct
            for n in range(max(0,32-s-c,32-s-duplicates//3), min(nmax,total-e)+1):
                for m in range(min(mmax,total-e-n)+1):
                    q = total-e-n-m
                    if q > qmax or q+e < spill or not covers(s,m):
                        continue
                    if n+m < 32-s or 4*n+m < 4*(32-s):
                        continue
                    yield n,m,q,e

    for tier9 in at(9,r9,(n4,m4,q4,e4),8):
        for tier16 in at(16,r16,tier9,1):
            for tier25 in at(25,r25,tier16,0):
                max_m0 = t-n0-max(64,p+32+d,q1)
                for m0 in range(max(2*p,m1,128-4*n0), max_m0+1):
                    q0 = t-n0-m0
                    yield (m0,q0,*tier9,*tier16,*tier25)


def incidence(c,p):
    g = (c+3)//4
    return max(120+c+g, 121 if p < 40 else 0,
               122+c+c//4 if p <= 38 or 4*p < 152+3*c+g else 0)


def profiles(p, c, directions):
    # Endpoint degree/selector inequalities from 590's frontier, before
    # named-selector separators. Each projection is generated only once.
    slack = 4*directions+8*p-480-c
    for branch in range(2*c, min(slack//2, 2*p-directions)+1):
        leaves = 2*p-directions-branch
        if leaves > directions:
            continue
        for isolates in range((slack-2*branch)//8+1):
            if leaves+isolates > directions:
                continue
            for high in range(16):
                for near in range(16-high):
                    excess = slack-2*branch-8*isolates-2*high-near
                    if excess < 0:
                        continue
                    allowance = (2+branch)*near
                    if excess == 0:
                        allowance -= c*max(0, near-1)
                    if allowance < (directions-leaves-isolates)*max(0, 2-high):
                        continue
                    if high == 2 and (224 > 7*leaves+4*allowance or
                                       224+c > 6*leaves+branch+4*(2+branch)*near):
                        continue
                    if high == 3 and 32 > leaves+allowance:
                        continue
                    if high == 4 and branch == near == 0 and leaves < 32:
                        if 320 > 4*max(0, directions-leaves)+9*leaves:
                            continue
                    yield p, c, directions, branch, isolates, high, near


def table(path, columns, rows):
    with path.open("w") as stream:
        print(*columns, sep="\t", file=stream)
        for row in sorted(rows):
            print(*row, sep="\t", file=stream)


def main():
    previous = next(ATTEMPTS.glob("attempt_0590_*/work/named449.jsonl"))
    screened = {}
    for line in previous.read_text().splitlines():
        item = json.loads(line)
        shape = tuple(item["profile"])
        if item["remaining"] and shape != OLD:
            screened[shape] = item
    triples = {shape[:3] for shape in screened}
    rows = native_rows()
    supplies = set()
    joined = set()
    branch_counts = defaultdict(Counter)
    addresses = defaultdict(list)
    for row in rows:
        c, p = row[0], row[7]
        for directions, clean, mix, m1 in supply_lifts(row):
            supplies.add((*row, directions, clean, mix, m1))
            for shape in profiles(p, c, directions):
                branch_counts[p]["before_selector"] += 1
                if shape in screened:
                    joined.add((*row, *shape[2:], clean, mix, m1))
            if (p,c,directions) in triples:
                key = (*row,directions,m1)
                if key not in addresses:
                    addresses[key] = list(address_lifts(row,directions,m1))
    table(WORK/"supplies.tsv", NAMES+["D","clean","mix","m1"], supplies)
    table(WORK/"joined.tsv", NAMES+PROFILE[2:]+["clean","mix","m1"], joined)

    address_rows = {
        (*r, *lift) for r in joined for lift in addresses[(*r[:15],r[-1])]
    }
    table(WORK/"address_lifts.tsv",
          NAMES+PROFILE[2:]+["clean","mix","m1","m0","q0"]+
          [kind+str(s) for s in (9,16,25) for kind in ("n","m","q","e")],
          address_rows)
    full = defaultdict(list)
    for row in sorted(joined):
        c, p = row[0], row[7]
        shape = (p, c, *row[14:19])
        full[shape].append(row)
    address_by_profile = defaultdict(list)
    address_by_read = defaultdict(list)
    for row in sorted(address_rows):
        address_by_profile[(row[7],row[0],*row[14:19])].append(row)
        address_by_read[row[:14]].append(row)
    table(WORK/"physical_rows.tsv", NAMES, address_by_read)
    summary = {}
    for p in sorted({r[7] for r in rows}):
        records = [row for row in joined if row[7] == p]
        profiles_at_p = [shape for shape in full if shape[0] == p]
        summary[p] = dict(
            native=sum(row[7] == p for row in rows),
            supply_rows=len({r[:14] for r in supplies if r[7] == p}),
            supply_lifts=sum(row[7] == p for row in supplies),
            pre_selector_lifts=branch_counts[p]["before_selector"],
            read_rows=len({r[:14] for r in records}),
            read_direction_rows=len({r[:15] for r in records}),
            profiles=len(profiles_at_p),
            joined_lifts=len(records),
            address_compatible_read_rows=sum(r[7]==p for r in address_by_read),
            address_compatible_profiles=sum(shape[0]==p for shape in address_by_profile),
            address_compatible_joined_lifts=len({r[:22] for r in address_rows if r[7]==p}),
            address_lifts=sum(r[7]==p for r in address_rows),
        )
    (WORK/"multiplicities.json").write_text(json.dumps({
        "by_product": summary,
        "profiles": [
            dict(profile=shape, lifted_rows=len(lifts),
                 read_rows=len({r[:14] for r in lifts}),
                 surviving_named_selectors=sum(n for _,_,n in screened[shape]["remaining"]),
                 selector_witness=screened[shape]["remaining"][0],
                 address_lifts=len(address_by_profile[shape]),
                 address_witness=next(iter(address_by_profile[shape]),None),
                 witness=lifts[0])
            for shape, lifts in sorted(full.items())
        ],
        "physical_read_rows": [
            dict(read_row=read_row, address_lifts=len(lifts), witness=lifts[0])
            for read_row,lifts in sorted(address_by_read.items())
        ],
    }, indent=2)+"\n")
    for p, counts in summary.items():
        print(p, counts)
    print("totals", len(rows), len(supplies), len(joined), len(full),
          len(address_by_read), sum(bool(lifts) for lifts in address_by_profile.values()),
          len(address_rows))


if __name__ == "__main__":
    main()
