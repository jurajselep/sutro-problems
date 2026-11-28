"""Fixed-boundary schedule DP with dominance between exact live-clique profiles."""
import argparse
from collections import Counter
from functools import lru_cache
from pathlib import Path
import random
import sys

WORK = Path(__file__).resolve().parent
SWARM = WORK.parents[2]
sys.path.insert(0, str(next(SWARM.glob("attempts/attempt_0075*/work"))))
import exact_alloc as ea


def mask(values):
    result = 0
    for value in values:
        result |= 1 << value
    return result


def subset(a, b):
    return a & b == a


def extend(profile, clique):
    if any(subset(clique, old) for old in profile):
        return profile
    return tuple(sorted([old for old in profile if not subset(old, clique)] + [clique]))


def dominates(left, right):
    return all(any(subset(a, b) for b in right) for a in left)


def profiles(pg, life, tiers, left, right, width, band, rng, spine, regions=()):
    n, birth, end, _, _, _ = life
    m = right - left
    all_done = (1 << m) - 1
    local = pg.ops[left:right]
    ingress = [v for v in range(n) if birth[v] <= left < end[v]]
    relevant = ingress + [op.dest for op in local]
    users = {v: 0 for v in relevant}
    prereq = []
    prior_pinned = 0
    pinned = set(rng.sample(range(m), min(spine, m)))
    for i, op in enumerate(local):
        pred = 0
        for src in op.srcs:
            users[src] |= 1 << i
            if birth[src] > left:
                pred |= 1 << (birth[src]-left-1)
        if i in pinned:
            pred |= prior_pinned
            prior_pinned = 1 << i
        prereq.append(pred)

    # Persistent values consume the same tier capacity at every internal cut.
    # Project exterior cliques only when they contain *all* persistent values.
    persistent = mask(v for v in ingress if end[v] > right)
    affected = mask(relevant) ^ persistent
    fixed = ()
    for gap in range(len(pg.ops)+1):
        if any(lo < gap < hi for lo, hi in (regions or ((left,right),))):
            continue
        live = mask(v for v in range(n) if birth[v] <= gap < end[v])
        if subset(persistent, live):
            fixed = extend(fixed, live & affected)

    changing = [(1 << v, 0 if birth[v] <= left else 1 << (birth[v]-left-1),
                 users[v], end[v] > right)
                for v in relevant if affected & (1 << v)]

    @lru_cache(None)
    def cut(done):
        return sum(bit for bit, producer, consumers, outgoing in changing
                   if (not producer or done & producer)
                   and (outgoing or consumers & (all_done ^ done)))

    tier_masks = [mask(v for v in relevant if tiers[v] == t) for t in range(1, 9)]
    residual = [2*t-1 - (persistent & tm).bit_count()
                for t, tm in enumerate(tier_masks, 1)]

    @lru_cache(None)
    def penalty(clique):
        overflow = [max(0, (clique & tm).bit_count() - cap)
                    for tm, cap in zip(tier_masks, residual)]
        return sum(overflow), clique.bit_count()

    @lru_cache(None)
    def rank(profile):
        costs = [penalty(c) for c in profile]
        return (max((p for p, _ in costs), default=0), sum(p for p, _ in costs),
                max((s for _, s in costs), default=0), len(profile),
                sum(s for _, s in costs))

    layers = {0: {(): ()}}
    merged = trimmed = transitions = 0
    for step in range(m):
        following = {}
        for done, entries in layers.items():
            for i in range(max(0, step-band), min(m, step+band+1)):
                bit = 1 << i
                if done & bit or prereq[i] & ~done:
                    continue
                new_done = done | bit
                clique = cut(new_done)
                implied = any(subset(clique, c) for c in fixed)
                dest = following.setdefault(new_done, {})
                for profile, order in entries.items():
                    transitions += 1
                    new_profile = profile if implied else extend(profile, clique)
                    if new_profile in dest or any(dominates(old, new_profile) for old in dest):
                        merged += 1
                        continue
                    dominated = [old for old in dest if dominates(new_profile, old)]
                    for old in dominated:
                        del dest[old]
                    merged += len(dominated)
                    dest[new_profile] = order + (i+left,)
                if len(dest) > width * 2:
                    keep = sorted(dest, key=rank)[:width]
                    trimmed += len(dest) - len(keep)
                    following[new_done] = {p: dest[p] for p in keep}
        if len(following) > 480:
            keep = sorted(following, key=lambda d: min(map(rank, following[d])))[:480]
            keep_set = set(keep)
            trimmed += sum(len(following[d]) for d in following if d not in keep_set)
            following = {d: following[d] for d in keep}
        layers = following
    entries = layers.get(all_done, {})
    return [entries[p] for p in sorted(entries, key=rank)], (transitions, merged, trimmed)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--anchor", type=Path, default=WORK/"control.ir")
    ap.add_argument("--windows", required=True)
    ap.add_argument("--width", type=int, default=8)
    ap.add_argument("--band", type=int, default=5)
    ap.add_argument("--spine", type=int, default=0)
    ap.add_argument("--retain", type=int, default=10)
    ap.add_argument("--label", default="probe")
    args = ap.parse_args()
    ir = args.anchor.read_text()
    anchor = ea.verify_and_score_ir(ir)
    pg, addresses = ea.parse_ir_to_ssa(ir)
    life = ea.extract_liveness_and_cliques(pg)
    tiers = [ea.addr_cost(addresses[v]) for v in range(life[0])]
    rng = random.Random(251)
    seen = {tuple(range(len(pg.ops)))}
    best = (10000, 10000)
    for window in args.windows.split(","):
        left, right = map(int, window.split(":"))
        orders, stats = profiles(pg, life, tiers, left, right, args.width, args.band, rng, args.spine)
        results = Counter()
        for order in orders[:args.retain]:
            complete = tuple(range(left)) + order + tuple(range(right, len(pg.ops)))
            if complete in seen:
                continue
            seen.add(complete)
            q = ea.canonicalize_ssa(ea.SSAProgram([pg.ops[i] for i in complete], pg.outputs))
            qlife = ea.extract_liveness_and_cliques(q)
            placement, cost, exact = ea.solve_tier_exact(
                q, cutoff=max(anchor + 7, 672), max_tier=8, time_limit=0.8)
            results[(cost, exact, bool(placement))] += 1
            if not placement:
                continue
            candidate = ea.emit_ir_from_ssa(q, placement)
            assert ea.verify_and_score_ir(candidate) == cost
            spans = sum(e-b for b, e in zip(qlife[1], qlife[2]))
            if (cost, spans) < best:
                best = cost, spans
                (WORK/f"{args.label}_best.ir").write_text(candidate)
                (WORK/f"{args.label}_order.txt").write_text(repr(complete)+"\n")
                print("best", best, window, order, flush=True)
        print("window", window, "profiles", len(orders), "counts", stats, "coloring", dict(results), flush=True)
    print("summary", anchor, best, "new orders", len(seen)-1, flush=True)


if __name__ == "__main__":
    main()
