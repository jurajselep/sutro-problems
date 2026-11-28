"""Filter the shared scan without changing its row-generation logic."""
from collections import Counter
from pathlib import Path
import subprocess

work = Path(__file__).resolve().parent
scripts = work.parents[2] / "scripts"
flags = "--exact-tier-one --arrival --operand-charge --copy-charge".split()
source = (scripts / "extremal_batch.rs").read_text()
anchor = "let rows = if cuts.saturation {"
assert source.count(anchor) == 1
(work / "trace_scan.rs").write_text(source.replace(anchor,
    'for t in lo..=hi { eprintln!("{c} {p} {n4} {m4} {q4} {t} {cover9}"); }\n' + anchor))
subprocess.run(["rustc", "--edition=2021", "-O", work/"trace_scan.rs", "-o", work/"trace_scan"], check=True)

def rows(cap):
    scan = subprocess.run([work/"trace_scan", "count", str(cap), *flags],
                          check=True, capture_output=True, text=True)
    raw = scan.stderr.splitlines()
    assert len(raw) == int(scan.stdout)
    for line in raw:
        c,p,n4,m4,qmin,t,cover9 = map(int,line.split())
        rmin = max(34, max(23-c,0)+7+max(0,cover9-t))
        for n0 in range(max(0,32-c), min(t-2*p-64,t-3*p-32)+1):
            if not (538+5*c <= 2*t+2*m4+4*p or 408+5*c <= 2*n0+2*m4+8*p):
                continue
            if 656+3*c > 2*t+2*n0+4*m4+4*p:
                continue
            r9 = max(rmin, (759-2*t-2*n0-c-4*p)//4,
                     min((589+3*c-2*t-4*p)//2,(523+3*c-2*t-2*p)//2))
            budget = cap-58-t-p-n4-m4-r9
            for q4 in range(max(0,qmin),budget-12+1):
                for e4 in range(max(12,13-q4), min(16,budget-q4)+1):
                    for q1 in range(max(q4,32,(p+33)//2),budget-q4-e4-max(0,31-c)+1):
                        for n1 in range(max(n4,0,31-c,(531+5*c-6*p)//4-m4-q1),
                                        min(n0,budget-q4-e4-q1)+1):
                            yield (c,p,n4,m4,t), (q4,e4,q1,n0,n1,r9), 3*n4+m4

if __name__ == "__main__":
    for cap in (435,436,437):
        cases = list(rows(cap))
        print(cap, "projected",len({r for r,*_ in cases}),"explicit",len(cases))
        print("Q4,CUT, slack",sorted(Counter((v[0], cut, 2*v[2]-r[1]-32)
                                           for r,v,cut in cases).items()))
        print("Q4 floor",[(floor,len({r for r,v,_ in cases if v[0]>=floor})) for floor in range(6)])
        if cap == 436:
            for r,v,cut in cases:
                print(r,v,cut)
