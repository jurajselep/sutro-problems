"""Rank-triangle and suffix-reserve replay on the actual typed event order."""
from collections import Counter
import json

from ortools.sat.python import cp_model

from ranked_projection import WORK, PARENT


def check(record, mode):
    model = cp_model.CpModel()
    mem = dict.fromkeys(record["inputs"], 0)
    cuts = []
    slow = []
    slow_ranks = []
    for i, (op, dst, operands, flag, _) in enumerate(record["events"]):
        cuts.append((tuple(mem.get(a, 0) for a in range(1, 5)), len(slow)))
        ranks = [mem[a] for a in operands]
        for address, rank in zip(operands, ranks, strict=True):
            if address > 4 and not isinstance(rank, int):
                high = model.new_bool_var(f"high_{i}_{len(slow)}")
                model.add(rank >= 2).only_enforce_if(high)
                model.add(rank == 1).only_enforce_if(high.Not())
                slow.append(high)
                slow_ranks.append((rank, dst))
        result = model.new_int_var(1, 16, f"rank_{i}") if flag else 0
        if op == "copy":
            model.add(result == ranks[0])
        elif op == "mul":
            model.add(result == int(flag))
        else:
            left, right = ranks
            model.add(result <= left + right)
            model.add(left <= result + right)
            model.add(right <= left + result)
        mem[dst] = result
    cuts.append((tuple(mem.get(a, 0) for a in range(1, 5)), len(slow)))
    assert len(slow) == record["row"][5]
    if 1 <= mode and len(slow) <= 2:
        model.add(sum(slow) >= 1)
        if len(slow) == 1:
            rank, dst = slow_ranks[0]
            model.add(rank >= 3)
            model.add(dst <= 4)
    if 2 <= mode:
        for ranks, spent in cuts:
            remaining = slow[spent:]
            if len(remaining) <= 2:
                for rank in ranks:
                    bound = model.add(rank >= 4 - len(remaining))
                    bound.only_enforce_if([read.Not() for read in remaining])
    if 3 <= mode:
        for address in record["exits"]:
            model.add(mem[address] == 4)
    solver = cp_model.CpSolver()
    solver.parameters.num_workers = 1
    answer = solver.solve(model)
    assert answer in (cp_model.OPTIMAL, cp_model.INFEASIBLE), solver.status_name(answer)
    return answer == cp_model.OPTIMAL


if __name__ == "__main__":
    archive = json.loads((PARENT / "traces448.json").read_text())["paths"]
    repaired = json.loads((WORK / "repaired_traces.json").read_text())
    for name, paths in (("archive", archive), ("rank-two-seeds", [r for r in repaired if r["seeds"] == 2]),
                        ("rank-three-seeds", [r for r in repaired if r["seeds"] == 3])):
        print(name, len(paths),
              [dict(Counter(p["row"][5] for p in paths if check(p, mode)))
               for mode in range(4)])
