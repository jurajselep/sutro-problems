"""Join complete read tuples with exact endpoint counts and per-tier supplies."""
from collections import Counter
from pathlib import Path
import itertools
import json
import subprocess

WORK = Path(__file__).resolve().parent
ROOT = WORK.parents[2]
A165 = next(ROOT.glob("attempts/attempt_0165_*")) / "work"
A203 = next(ROOT.glob("attempts/attempt_0203_*")) / "work"

def read_rows(cap, flag):
    return [tuple(map(int, line.split())) for line in subprocess.check_output(
        [ROOT / "scripts/extremal-scan", "joint-reserve", "cases", str(cap), flag],
        text=True).splitlines()]

def caps(row, compressed):
    c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25,d = row
    h = max(120+c+(c+3)//4, 121 if p<40 else 120)
    if p<=38 or 4*p<152+3*c+(c+3)//4:
        h = max(h,122+c+c//4)
    if h > min(n1+m4+2*p+d+4, c+n1+2*p+r9+d-22,
               (c+n0+4*p+r9+2*d+10)//2,
               (c+2*n0+2*m4+4*p+2*d-24)//2,
               (3*c+2*n0+4*p+2*r9+2*d-76)//2,
               (c+n0+2*m4+t0+2*p-88)//2):
        return
    if 2*h+29>m4+t0+2*p and 2*h>n0+m4+4*p+36:
        return
    if 2*h+55>c+t0+2*p+r9 and 2*h>c+n0+4*p+r9+10:
        return
    cap4 = n1+m4+d+4 - (3 if compressed and n4<28 else 0)
    for n9 in range(max(0,23-c), min(n4,r9-8)+1):
        m9 = min(m4,r9-8-n9)
        cap9 = 9+m9+n1+d - (3 if compressed and n9<23 else 0)
        lo = h-2*p
        hi = min(cap4,cap9,(c+n0+r9+2*d+10)//2,(n0+m4+2*d+36)//2)
        yield from ((p,c,v) for v in range(lo,hi+1))

def main():
    graph = {}
    def possible(family):
        if family not in graph:
            p,c,v=family
            graph[family] = json.loads(subprocess.check_output(
                [A165 / "frontier", *map(str,(p,v,c))]))["survivors"]
        return graph[family]
    cuts211 = {(39,0,43),(38,1,47)}
    cuts193 = {(36,0,51),(38,0,46),(40,2,44)}
    full = []
    for cap in (447,448):
        rows = read_rows(cap, "--frequent-surplus")
        for compressed in (False,True):
            lifts = [(row,family) for row in rows for family in sorted(set(caps(row,compressed)))]
            graph_lifts = [(row,family) for row,family in lifts if possible(family)]
            joined = [(row,family) for row,family in graph_lifts if family not in cuts211]
            print(cap, compressed, "raw tuples", len(rows), "lifted", len(set(r for r,_ in lifts)),
                  "after 165", len(set(r for r,_ in graph_lifts)), "after 211", len(set(r for r,_ in joined)))
            print(Counter(f for _,f in joined))
            if cap == 448 and compressed:
                full = joined
    for row,family in full:
        print(*row, " | ",*family, "193 cross-pencil" if family in cuts193 else "")
    (WORK / "joined.json").write_text(json.dumps(full, indent=2)+"\n")

if __name__ == "__main__":
    main()
