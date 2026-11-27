"""Test alternate same-gap copy orders and sibling 667 outer seeds."""
import argparse
import subprocess
from pathlib import Path

import topology as t
from combine_neutral import load_seen, load_layout, shape_key

W = t.W


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--seed", type=Path, action="append", default=[])
    p.add_argument("--count", type=int, default=8)
    a = p.parse_args()
    seen = load_seen()
    for i in range(a.count):
        n = 301 + i
        src = a.seed[i % len(a.seed)] if a.seed else t.INPUT
        print("layout", n, src.name, flush=True)
        t.prepare(src, 18, n)
        raw = W/f"order{n}.raw"
        with (W/f"layout{n}.data").open() as inp, raw.open("w") as out:
            subprocess.run([W/"topology_wide", "667", "90"], stdin=inp, stdout=out, check=True)
        t.DATA = load_layout(n)
        new = []
        for line in sorted(raw.read_text().splitlines(), key=lambda x: int(x.split()[0])):
            _, changes = t.load_job(line)
            key = shape_key(t.build(changes))
            if key in seen:
                continue
            seen.add(key)
            new.append(line)
        shortlist = raw.with_suffix(".txt")
        shortlist.write_text("".join(line+"\n" for line in new))
        print(f"{len(new)} previously unseen survivors", flush=True)
        if new:
            t.recolor(n, shortlist, 10000, 1, 8, .5, 667)
        if (W/"improved.ir").exists():
            return


if __name__ == "__main__":
    main()
