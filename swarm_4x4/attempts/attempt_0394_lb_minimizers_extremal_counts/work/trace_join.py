"""Cross-check muted forward replay against independent version-based demand."""
from functools import reduce
from operator import xor
from pathlib import Path
import sys

sys.dont_write_bytecode = True
work = Path(__file__).resolve().parent
attempts = work.parents[1]
sys.path.insert(0, str(next(attempts.glob("attempt_0159_*/work"))))
from trace_ports import build
from matmul.matmul import _parse

retention = next(attempts.glob("attempt_0379_*/work/retention_60.ir"))
lines = retention.read_text().splitlines()
relay = lines.index("copy 25,60")
lines[relay + 1:relay + 1] = [
    "mul 100,1,2", "mul 101,1,2", "sub 102,100,101", "add 25,25,102",
]
cancellation = work / "retention_with_fresh_cancellation.ir"
cancellation.write_text("\n".join(lines) + "\n")
paths = [retention, cancellation, next(attempts.glob("attempt_0379_*/work/recomputation_60.ir"))]
paths += [next(attempts.glob(f"attempt_0378_*/work/{name}.ir"))
          for name in ("charged_quadratic", "fresh_quadratic", "cheap_chain_quadratic")]

for path in paths:
    cost, states, args, kinds, dst, quad, outs = build(path, with_linear=False)
    _, _, output_cells = _parse(path.read_text())
    counts = dict(checks=0, isolated_high=0, nonzero_canceling_fresh=0)
    for cut in range(len(args) + 1):
        muted = {addr: quad[version] for addr, version in states[cut].items()}
        for t in range(cut + 1, len(args) + 1):
            muted[dst[t]] = (0 if kinds[t] == "mul"
                             else reduce(xor, (muted[a] for _, a in args[t]), 0))
        for out, out_version in zip(output_cells, outs):
            pending = {out_version}
            fresh = []
            for t in range(len(args), cut, -1):
                if t not in pending:
                    continue
                pending.remove(t)
                if kinds[t] == "mul":
                    fresh.append(t)
                else:
                    for v, _ in args[t]:
                        pending.symmetric_difference_update((v,))
            retained = reduce(xor, (quad[v] for v in pending), 0)
            recomputed = reduce(xor, (quad[v] for v in fresh), 0)
            assert retained == muted[out]
            assert retained ^ recomputed == quad[out_version]
            counts["checks"] += 1
            cap = 25
            if out > cap:
                continue
            for addr, version in states[cut].items():
                if addr <= cap:
                    continue
                isolated = retained & quad[version]
                for other in states[cut].values():
                    if other != version:
                        isolated &= ~quad[other]
                if not isolated:
                    continue
                assert version in pending
                assert any(t > cut and kinds[t] != "mul" and (version, addr) in ports
                           for t, ports in args.items())
                counts["isolated_high"] += 1
                fresh_support = 0
                for v in fresh:
                    fresh_support |= quad[v]
                if isolated & fresh_support & ~recomputed:
                    counts["nonzero_canceling_fresh"] += 1
    if path == cancellation:
        assert counts["nonzero_canceling_fresh"] > 0
    print(path.name, cost, counts)
