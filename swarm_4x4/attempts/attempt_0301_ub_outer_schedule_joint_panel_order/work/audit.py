"""Compare retained exchange windows against their matched pure-copy routes."""
import ast
from collections import Counter
from pathlib import Path
import sys

from exchange import WORK, base, ea, evaluate, rewrite


def costs(ir):
    addresses = ea.mm._parse(ir)
    result = Counter()
    for code, operands in addresses[1]:
        result[code] += sum(ea.addr_cost(addr) for addr in operands[1:])
    result["exit"] = sum(ea.addr_cost(addr) for addr in addresses[2])
    return dict(sorted(result.items()))


def audit(case, handoff=False):
    pair, runs, lead, route, expected = case
    exchange = rewrite(pair, runs, lead=lead, first_route=route, handoff=handoff)
    pure = rewrite(pair, runs, variant="copy", lead=lead, first_route=route, handoff=handoff)
    for name, trace in (("exchange", exchange), ("copy", pure)):
        score, exact, ir = evaluate(trace, 5)
        assert exact
        if name == "exchange":
            assert score == expected
        print(name, score, costs(ir), "peak", ea.extract_liveness_and_cliques(trace)[-1])
        yield name, score, ir


if __name__ == "__main__":
    print("control", costs((WORK / "control.ir").read_text()),
          "peak", ea.extract_liveness_and_cliques(base)[-1])
    for argument in sys.argv[1:]:
        mode = Path(argument).stem.removesuffix("_best")
        print(mode)
        for kind, _, ir in audit(ast.literal_eval(Path(argument).read_text()), mode == "handoff"):
            if kind == "copy":
                (WORK / f"{mode}_matched.ir").write_text(ir)
