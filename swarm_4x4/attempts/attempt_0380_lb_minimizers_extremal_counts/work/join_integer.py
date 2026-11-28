import json
import re
from hashlib import sha256
from pathlib import Path

from z3 import Implies, Int, Ints, Or, Solver, Sum, sat, unsat

attempts = Path(__file__).resolve().parents[2]
def peer(id, path):
    return next(attempts.glob(f"attempt_{id}_*")) / path

profiles_source = peer("0203", "candidate/lean/Matmul4x4/Proofs/Cap448Profiles.lean").read_text()
profile_list = profiles_source.split("def possibilities : List Profile := [")[1].split("]")[0]
profiles = [tuple(map(int, match)) for match in re.findall(r"\((\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+)\)", profile_list)]
assert len(profiles) == 45
archive = peer("0237", "work/frontier448.txt")
scan = Path(__file__).with_name("visibility448.txt")
census = json.loads(peer("0219", "work/frontier.json").read_text())["caps"][0]
assert sha256(scan.read_bytes()).hexdigest() == census["rows_sha256"]
groups = {(g["frequent"],g["products"],g["distinct_min"],g["distinct_max"]):
          g["surviving_directions"] for g in census["groups"]}
projected = []
for index, line in enumerate(scan.read_text().splitlines()):
    vals = tuple(map(int, line.split()))
    c, n0, n1, _, m4, _, _, products, _, _, r9, _, _, cancels = vals
    floor = max(120+c+(c+3)//4, 121 if products < 40 else 120)
    if products <= 38 or 4*products < 152+3*c+(c+3)//4:
        floor = max(floor,(488+5*c)//4)
    ceiling = min(min((n0+s+32+2*cancels)//2,s+n1+cancels)
                  for s in (4+m4,r9+c-22))
    for distinct in groups[c,products,floor-2*products,ceiling]:
        projected.append((index,distinct,vals))
archived = []
for line in archive.read_text().splitlines():
    meta, data = line.split("|")
    index, distinct, *_ = map(int, meta.split())
    archived.append((index,distinct,tuple(map(int,data.split()))))
assert archived == projected and len(projected) == census["surviving_rows"]

paths = json.loads(peer("0323","work/traces448.json").read_text())["paths"]
footprints = json.loads(peer("0363","work/cut_frontier.json").read_text())
path_by_row = {tuple(path["row"]): i for i,path in enumerate(paths,1)}
assert set(path_by_row) == {vals for _,_,vals in projected}
fixed = {cut["path"]: cut for cut in footprints if cut["threshold"] == 4}
clean, mixed, m9 = Ints("clean mixed m9")
dimensions = [0,8,12,16,16,20,20,24,24,24,28,28,28,32,32,32,32]
linear = [Int(f"linear_{i}") for i in range(18)]
quad = [Int(f"quad_{i}") for i in range(18)]
cheap_exit = [Int(f"cheap_exit_{i}") for i in range(1,17)]

def relaxed_footprints(linear_budget, quad_budget, cheap_exits):
    """Project all permanent-write cuts with freely placed reads and exits."""
    solver = Solver()
    for counter in (linear,quad):
        solver.add(counter[0] == 0)
        solver.add(*(a <= b for a,b in zip(counter,counter[1:])))
    solver.add(linear[-1] == linear_budget, quad[-1] == quad_budget)
    solver.add(*(Or(x == 0, x == 1) for x in cheap_exit), Sum(cheap_exit) == cheap_exits)
    for lo in range(17):
        for hi in range(lo+1,18):
            if lo == 0:
                solver.add(linear[hi] >= max(0,dimensions[min(hi,16)]-4))
                continue
            for carried in range(min(lo, cheap_exits)+1):
                targets = min(hi,16)-lo+carried
                for external in range(quad_budget+1):
                    slots = 4+external
                    demand = min(dimensions[targets-e]+e for e in range(min(targets,slots)+1))
                    if demand > slots:
                        solver.add(Implies(
                            (Sum(cheap_exit[:lo]) == carried) & (quad[hi]-quad[lo] == external),
                            linear[hi]-linear[lo] >= demand-slots))
    status = solver.check()
    assert status in (sat, unsat)
    return status == sat
results = []
for index, distinct, vals in projected:
    c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, d = vals
    row_profiles = [row for row in profiles if row[:3] == (p,c,distinct)]
    assert row_profiles
    parity = [row for row in row_profiles if (p,c,distinct,row[5]) != (40,2,44,0)]
    solver = Solver()
    solver.add(clean >= 0, mixed >= 0, m9 >= 0, m9 <= m4, 31 + m9 <= c + r9)
    solver.add(480 + 5*clean <= 4*distinct + 8*p)
    solver.add(Implies(Or(p <= 38, 4*p < 152+3*clean+(clean+3)/4),
                       485+5*clean <= 4*distinct+8*p))
    for supply in [4 + m4 + n0, 9 + m9 + n0]:
        solver.add(32+2*distinct+mixed <= clean+2*(supply+d))
        solver.add(Implies(mixed == 0, 32+2*distinct <= clean+2*supply))
    hall = solver.check() == sat
    row = dict(index=index, variants=len(row_profiles), parity=len(parity), joined=hall and bool(parity))
    if row["joined"]:
        row["witness"] = {str(v): solver.model()[v].as_long() for v in [clean,mixed,m9]}
        row["counter_tuple"] = [c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25,d]
        row["profile"] = parity[0]
        row["free_footprint"] = relaxed_footprints(n4+m4, q4, 16-e4)
        cut = fixed[path_by_row[vals]]
        assert cut["available_linear_reads"] == n4+m4
        row["fixed_footprint"] = cut["footprint_pair"][0] <= n4+m4
        solver.push()
        solver.add(6*(32+distinct) <= 6*(4+m4+n0+d)+2*clean+2*p)
        row["conditional_component"] = solver.check() == sat
        solver.pop()
    results.append(row)
print(json.dumps(results,indent=2))
print("row/profile pairs",sum(r["variants"] for r in results),
      "after parity",sum(r["parity"] for r in results))
print("joint rows",sum(r["joined"] for r in results),
      "joint row/profile pairs",sum(r["parity"] for r in results if r["joined"]))

print("with free footprint shapes",sum(r.get("free_footprint", False) for r in results))
print("assuming the component assignment",sum(r.get("conditional_component",False) for r in results))
print("with saved footprint shapes",sum(r.get("fixed_footprint",False) for r in results))
