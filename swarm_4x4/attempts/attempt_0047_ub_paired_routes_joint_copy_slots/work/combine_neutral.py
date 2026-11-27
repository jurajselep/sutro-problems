"""Compose neutral route changes, exactly validate the anchors, and rescan two-copy moves."""
import collections
import itertools
import json
from pathlib import Path
import subprocess

import topology as t

W = t.W


def load_layout(n):
    return json.loads((W/f"layout{n}.json").read_text())


def shape_key(pg):
    return tuple(pg.ops), pg.outputs


def load_seen():
    seen = set()
    names = ["pairs.jsonl", "wide.jsonl", "full.jsonl"] + [p.name for p in W.glob("pair1*.jsonl")]
    for name in names:
        path = W/name
        if not path.exists():
            continue
        label = path.stem.removeprefix("pair")
        index = int(label) if label.isdigit() else 0
        t.DATA = load_layout(index)
        for line in path.read_text().splitlines():
            try:
                row = json.loads(line)
            except json.JSONDecodeError:
                continue
            if row["cost"] == 10**9:
                continue
            changes = {int(k): v for k, v in row["changes"].items()}
            seen.add(shape_key(t.build(changes)))
    return seen


def compose():
    t.DATA = load_layout(0)
    options = collections.defaultdict(dict)
    for line in (W/"pairs.jsonl").read_text().splitlines():
        row = json.loads(line)
        if not row["witness"]:
            continue
        for k, v in row["changes"].items():
            options[int(k)][json.dumps(v)] = v
    anchors = []
    for options_tuple in itertools.product(*(list(s.values())+[None] for s in options.values())):
        d = {r: v for r, v in zip(options, options_tuple) if v is not None}
        if len(d) < 3:
            continue
        pg = t.build(d)
        assn, cost, optimal = t.ea.solve_tier_exact(pg, max_tier=8, time_limit=.5, cutoff=668)
        if not assn:
            print("anchor rejected", sorted(d), cost, optimal, flush=True)
            continue
        anchors.append((d, t.ea.emit_ir_from_ssa(pg, assn)))
    return anchors


def main():
    anchors = compose()
    seen = load_seen()
    print("anchors", len(anchors), "previously checked unique", len(seen), flush=True)
    anchors.sort(key=lambda pair: -len(pair[0]))
    for n, (changes, ir) in enumerate(anchors, 201):
        path = W/f"anchor{n}.ir"
        path.write_text(ir)
        print("anchor", n, changes, flush=True)
        t.prepare(path, 16, n)
        raw = W/f"anchor{n}.raw"
        with (W/f"layout{n}.data").open() as inp, raw.open("w") as out:
            subprocess.run([W/"topology_wide", "667", "60"], stdin=inp, stdout=out, check=True)
        t.DATA = load_layout(n)
        new = []
        for line in sorted(raw.read_text().splitlines(), key=lambda x: int(x.split()[0])):
            _, changes = t.load_job(line)
            key = shape_key(t.build(changes))
            if key in seen:
                continue
            seen.add(key)
            new.append(line)
        out = W/f"anchor{n}.txt"
        out.write_text("".join(line+"\n" for line in new))
        if new:
            t.recolor(n, out, 10000, 1, 8, .5, 667)
        if (W/"improved.ir").exists():
            return


if __name__ == "__main__":
    main()
