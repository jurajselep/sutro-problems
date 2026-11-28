"""Finite chronology projection on fixed operation and port/destination tiers."""
from collections import Counter
from itertools import product
import json
from math import isqrt
from pathlib import Path

from ortools.sat.python import cp_model

WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parents[1]


def peer(n, relative):
    return next(ATTEMPTS.glob(f"attempt_{n:04d}_*")) / relative


def tier(addr):
    return isqrt(addr - 1) + 1


def read_ir(path):
    lines = path.read_text().splitlines()
    events = []
    for line in lines[1:-1]:
        op, args = line.split()
        dst, *sources = map(int, args.split(","))
        if op != "copy" and len(sources) == 1:
            sources.insert(0, dst)
        events.append((op, dst, sources))
    return dict(inputs=list(map(int, lines[0].split(","))),
                exits=list(map(int, lines[-1].split(","))), events=events)


def cost(trace):
    return sum(tier(a) for _, _, src, *_ in trace["events"] for a in src) + sum(
        map(tier, trace["exits"]))


def alternating_rank(poly):
    rows = [0] * 32
    for monomial in poly:
        if len(monomial) == 2 and monomial[0] != monomial[1]:
            x, y = monomial
            rows[x] ^= 1 << y
            rows[y] ^= 1 << x
    pivots = {}
    for row in rows:
        while row:
            lead = row.bit_length()
            if lead not in pivots:
                pivots[lead] = row
                break
            row ^= pivots[lead]
    assert len(pivots) % 2 == 0
    return min(4, len(pivots) // 2)


def observed_row(trace):
    memory = {a: {(i,)} for i, a in enumerate(trace["inputs"])}
    counts = Counter()
    for op, dst, sources in trace["events"]:
        values = [memory[a] for a in sources]
        ranks = [alternating_rank(v) for v in values]
        if op == "copy":
            result, = values
        elif op in ("add", "sub"):
            result = values[0] ^ values[1]
        else:
            result = set()
            for left, right in product(*values):
                mono = tuple(sorted(left + right))
                result.symmetric_difference_update({mono})
        rank = alternating_rank(result)
        assert (*ranks, rank) in rank_rows(op, len(ranks))
        for a, r in zip(sources, ranks, strict=True):
            if r:
                counts["q1"] += a > 1
                counts["q4"] += a > 4
                counts["d"] += a > 1 and op in ("add", "sub") and rank == 0
            elif op == "mul":
                counts["m4"] += a > 4
            else:
                counts["n0"] += 1
                counts["n1"] += a > 1
                counts["n4"] += a > 4
        memory[dst] = result
    assert all(alternating_rank(memory[a]) == 4 for a in trace["exits"])
    return [counts[name] for name in ("c", "n0", "n1", "n4", "m4", "q4",
                                      "t0", "p", "q1", "e4", "r9", "r16", "r25", "d")]


def rank_rows(op, arity):
    if op == "copy":
        return [(i, i) for i in range(5)]
    if op == "mul":
        return [(a, b, r) for a, b in product(range(5), repeat=arity)
                for r in range(2)]
    # Rank triangle also applies to the reverse sum. Clipping preserves the
    # lower difference bound and the upper sum bound.
    return [(a, b, r) for a, b, r in product(range(5), repeat=3)
            if abs(a-b) <= r <= min(4, a+b)]


def solve(trace, layout, use_counters):
    model = cp_model.CpModel()
    input_count = Counter(map(tier, trace["inputs"]))
    events = [(op, tier(dst), [tier(a) for a in src])
              for op, dst, src, *_ in trace["events"]]
    tiers = range(1, max(max(layout), max(input_count),
                         *(max([dst, *src]) for _, dst, src in events)) + 1)
    # State per tier is an empty-cell count, five unlocked rank counts,
    # and the count of locked rank-four output values.
    memory = {k: [2*k-1-input_count[k], input_count[k], 0, 0, 0, 0, 0]
              for k in tiers}
    read_counts = {name: [] for name in ("n0", "n1", "n4", "m4", "q4", "q1", "d")}

    for pc, (op, dest, srcs) in enumerate(events):
        result = model.new_int_var(0, 4, f"rank_{pc}")
        out_zero = model.new_bool_var(f"zero_{pc}")
        model.add(result == 0).only_enforce_if(out_zero)
        model.add(result >= 1).only_enforce_if(~out_zero)
        ranks = []
        for port, source in enumerate(srcs):
            rank = model.new_int_var(0, 4, f"read_{pc}_{port}")
            ranks.append(rank)
            take = [model.new_bool_var(f"read_{pc}_{port}_{r}") for r in range(5)]
            model.add_exactly_one(take)
            model.add(rank == sum(r * take[r] for r in range(5)))
            for r, selected in enumerate(take):
                avail = memory[source][1+r]
                if r == 4:
                    avail += memory[source][6]
                model.add(avail >= 1).only_enforce_if(selected)
            if source > 1:
                read_counts["q1"].append(1 - take[0])
                if op in ("add", "sub"):
                    cancel = model.new_bool_var(f"cancel_{pc}_{port}")
                    model.add_min_equality(cancel, [1 - take[0], out_zero])
                    read_counts["d"].append(cancel)
            if source > 2:
                read_counts["q4"].append(1 - take[0])
                if op == "mul":
                    read_counts["m4"].append(take[0])
            if op != "mul":
                for name, threshold in (("n0", 0), ("n1", 1), ("n4", 2)):
                    if source > threshold:
                        read_counts[name].append(take[0])
        model.add_allowed_assignments([*ranks, result], rank_rows(op, len(ranks)))
        # Ports access the pre-write state. An eligible write can lock its cell
        # for the suffix; no later destination can choose a locked cell.
        old = memory[dest]
        evict = [model.new_bool_var(f"evict_{pc}_{r}") for r in range(6)]
        put = [model.new_bool_var(f"put_{pc}_{r}") for r in range(6)]
        model.add_exactly_one(evict)
        model.add_exactly_one(put)
        model.add(result == sum(min(r, 4) * put[r] for r in range(6)))
        nxt = [model.new_int_var(0, 2*dest-1, f"state_{pc}_{r}") for r in range(7)]
        for r in range(6):
            model.add(old[r] >= 1).only_enforce_if(evict[r])
            model.add(nxt[r] == old[r] - evict[r] + (put[r-1] if r else 0))
        model.add(nxt[6] == old[6] + put[5])
        model.add(nxt[6] <= layout[dest])
        memory[dest] = nxt

    for k in tiers:
        model.add(memory[k][6] == layout[k])
    if use_counters:
        row = dict(zip(("c", "n0", "n1", "n4", "m4", "q4", "t0", "p",
                        "q1", "e4", "r9", "r16", "r25", "d"), trace["row"]))
        for name, counts in read_counts.items():
            model.add(sum(counts) == row[name])

    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    solver.parameters.max_time_in_seconds = 8
    status = solver.solve(model)
    return solver.status_name(status)


def main():
    archive = json.loads(peer(323, "work/traces448.json").read_text())["paths"]
    rows = [int(line.split()[0]) for line in peer(237, "work/frontier448.txt").read_text().splitlines()]
    envelope = json.loads(peer(389, "work/movable.json").read_text())
    for source in (WORK.parent / "candidate/best_4x4.ir",
                   peer(392, "work/epoch_mixed.ir"), peer(392, "work/epoch_cancel.ir"),
                   peer(388, "work/recompute_control.ir")):
        trace = read_ir(source)
        trace["row"] = observed_row(trace)
        status = solve(trace, Counter(map(tier, trace["exits"])), True)
        print(source.name, cost(trace), status, flush=True)
        assert status in ("OPTIMAL", "FEASIBLE")
    summary = Counter()
    for row, trace, optimistic in zip(rows, archive, envelope, strict=True):
        assert cost(trace) == 448
        for layout in optimistic["matching_layouts"]:
            physical = Counter({k: n for k, n in enumerate(layout, 1)})
            rank_state = solve(trace, physical, False)
            joined = solve(trace, physical, True)
            print(row, layout, rank_state, joined, flush=True)
            summary[rank_state, joined] += 1
    print("tier skeletons:", len(archive), "optimistic layouts:", sum(summary.values()),
          "joint outcomes:", sorted(summary.items()), flush=True)


if __name__ == "__main__":
    main()
