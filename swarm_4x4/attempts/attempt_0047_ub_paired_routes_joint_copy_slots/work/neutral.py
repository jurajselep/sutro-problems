"""Expand fresh two-copy neighborhoods from structurally diverse optimal 667 ties."""
import argparse
import collections
import json
from pathlib import Path
import subprocess
import time

import topology as t

W = t.W


def distance(x, y):
    return sum(x.get(r) != y.get(r) for r in x.keys() | y.keys())


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--count", type=int, default=12)
    p.add_argument("--beam", type=int, default=55)
    p.add_argument("--start", type=int, default=100)
    p.add_argument("--prepare-only", action="store_true")
    a = p.parse_args()
    t.DATA = json.loads((W/"layout0.json").read_text())
    traces = []
    for line in (W/"pairs.jsonl").read_text().splitlines():
        try:
            row = json.loads(line)
        except json.JSONDecodeError:
            continue
        if row["witness"] and row["cost"] == 667:
            traces.append({int(k): v for k, v in row["changes"].items()})
    selected = [{}]
    template = t.DATA
    for i in range(a.start, a.start + a.count):
        if not traces:
            break
        trace = max(traces, key=lambda x: (min(distance(x,y) for y in selected),
                                            sum(len(v[0]) for v in x.values())))
        traces.remove(trace)
        selected.append(trace)
        pg = t.build(trace)
        assn, cost, opt = t.ea.solve_tier_exact(pg, max_tier=8, time_limit=3)
        assert cost == 667 and opt and assn
        src = W/f"neutral{i}.ir"
        src.write_text(t.ea.emit_ir_from_ssa(pg, assn))
        print(f"NEUTRAL {i} {trace}", flush=True)
        t.prepare(src, 16, i)
        raw = W/f"pair{i}.raw"
        with (W/f"layout{i}.data").open() as inp, raw.open("w") as out:
            subprocess.run([W/"topology", "667", str(a.beam)], stdin=inp, stdout=out, check=True)
        jobs = raw.read_text().splitlines()
        jobs.sort(key=lambda line: int(line.split()[0]))
        shortlist = W/f"pair{i}.txt"
        shortlist.write_text("".join(line+"\n" for line in jobs))
        if jobs and not a.prepare_only:
            t.recolor(i, shortlist, 10000, 1, 8, 0.75, 667)
        t.DATA = template
        if (W/"improved.ir").exists():
            return


if __name__ == "__main__":
    main()
