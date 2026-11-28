"""Recheck any allocation whose first pass did not finish."""
import ast
import re
import sys

from exchange import WORK, evaluate, rewrite

line_format = re.compile(r"^(\(\d+, \d+\)) (\[.*\]) (\d+) (\w+) (None|\d+) False$")
for mode in sys.argv[1:]:
    best = ast.literal_eval((WORK / f"{mode}_best.txt").read_text())[-1]
    checked = 0
    for line in (WORK / f"{mode}.log").read_text().splitlines():
        parsed = line_format.fullmatch(line)
        if parsed is None:
            continue
        pair, runs, lead, route, old_score = parsed.groups()
        case = (ast.literal_eval(pair), ast.literal_eval(runs), int(lead), route)
        trace = rewrite(case[0], case[1], lead=case[2], first_route=case[3],
                        handoff=mode == "handoff")
        score, exact, ir = evaluate(trace, 5)
        print(mode, pair, runs, lead, route, old_score, score, exact, flush=True)
        if exact and score is not None:
            checked += 1
            if score < best:
                best = score
                (WORK / f"{mode}_best.ir").write_text(ir)
                (WORK / f"{mode}_best.txt").write_text(repr((*case, score)) + "\n")
    print("resolved", mode, checked, flush=True)
