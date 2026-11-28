"""Search for a missing partial-sum addition between two archive graph vertices."""
from array import array
from bisect import insort
from collections import defaultdict
from itertools import combinations
from pathlib import Path
import argparse
import json
import sys

WORK=Path(__file__).resolve().parent
sys.path.insert(0,str(next(WORK.parents[1].glob("attempt_0550_ub_archive_bridge_*/work"))))
from bridge import ARCHIVE, ATTEMPTS, CELLS, TIER, graph, interfaces, rebuild, score_4x4, semantics, shortest, steps, trace


def physical(files,head,tail,a,b,da,db,z):
    first,i=head[-1]
    last,j=tail[0]
    parents=[head+[(first,k) for k in range(i+1,len(trace(ATTEMPTS/files[first])[1])+1)],
             [(last,k) for k in range(-1,j)]+tail]
    traces=[]
    for n,path in enumerate(parents):
        p=WORK/f"parent-{n}.ir"
        p.write_text(rebuild(files,path,False))
        traces.append(trace(p))
    prefix,suffix=traces
    cut=len(head)-1
    live=interfaces(prefix,False)[cut][0].copy()
    wanted=interfaces(suffix,False)[j][0]
    x=next(item for item in live if item[0]==a)
    y=next(item for item in live if item[0]==b)
    if da: live.remove(x)
    if db: live.remove(y)
    held={addr for _,addr in live}
    dst=next(addr for addr in CELLS if addr not in held and TIER[addr]==(z&7)+1)
    live.append((z,dst)); live.sort()
    assert [t for t,_ in live]==[t for t,_ in wanted]
    mapping={v:u for (_,u),(_,v) in zip(live,wanted)}
    used=set(mapping.values())
    for tier in range(1,9):
        left=[addr for addr in CELLS if TIER[addr]==tier and addr not in used]
        right=[addr for addr in CELLS if TIER[addr]==tier and addr not in mapping]
        assert len(left)==len(right)
        mapping.update(zip(right,left))
    rows=(WORK/"parent-0.ir").read_text().splitlines()[:cut+1]
    rows.append(f"add {dst},{x[1]},{y[1]}")
    def renamed(xs): return ",".join(str(mapping[q]) for q in xs)
    for op,dest,sources in suffix[1][j:]:
        rows.append(op+" "+renamed([dest,*sources]))
    rows.append(renamed(suffix[2]))
    return "\n".join(rows)+"\n"


def run(limit):
    files=[p for s,p in json.loads((ARCHIVE/"census.json").read_text()) if s<=2000][:limit]
    ids,edges,skipped=graph(files)
    rev=[{} for _ in edges]
    for u,neighbors in enumerate(edges):
        for v,link in neighbors.items():
            rev[v][u]=link
    d,before=shortest(edges,0)
    e,after=shortest(rev,1)
    del edges,rev
    floor={}
    for key,v in ids.items():
        s=semantics(key)
        floor[s]=min(floor.get(s,10**8),e[v])
    print("indexed",len(ids),"seams",flush=True)
    best=10**8
    witness=None
    feasible=0
    eligible=0
    for key,u in ids.items():
        codes=array("H"); codes.frombytes(key)
        by_cell=defaultdict(set)
        for code in codes:
            tag=code>>3
            if tag>32:
                by_cell[(tag-32)//16].add(code)
        for values in by_cell.values():
            for a,b in combinations(sorted(values),2):
                if a&b&(15<<3):
                    continue
                eligible+=1
                charge=(a&7)+(b&7)+2
                total=d[u]+charge
                zbase=(a|b)&~7
                for da,db in ((True,True),(True,False),(False,True),(False,False)):
                    target=list(codes)
                    if da: target.remove(a)
                    if db: target.remove(b)
                    insort(target,zbase)
                    sem=semantics(array("H",target).tobytes())
                    if total+floor.get(sem,10**8)>=best:
                        continue
                    target.remove(zbase)
                    for tier in range(8):
                        z=zbase+tier
                        move=target.copy()
                        insort(move,z)
                        v=ids.get(array("H",move).tobytes())
                        if v is None: continue
                        feasible+=1
                        if total+e[v]<best:
                            best=total+e[v]
                            witness=(u,v,a,b,da,db,z)
    summary=dict(programs=len(files)-skipped,states=len(ids),eligible_operand_pairs=eligible,
                 matched_after_pruning=feasible,free_cost=d[1],best_addition=best if witness else None)
    if witness:
        u,v,a,b,da,db,z=witness
        ir=physical(files,steps(u,before)[::-1],steps(v,after),a,b,da,db,z)
        assert score_4x4(ir)==best
        (WORK/f"addition-{limit}.ir").write_text(ir)
        candidate=WORK.parent/"candidate/best_4x4.ir"
        if best<score_4x4(candidate.read_text()): candidate.write_text(ir)
    (WORK/f"result-{limit}.json").write_text(json.dumps(summary))
    print(json.dumps(summary),flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--limit",type=int,default=24740)
    run(p.parse_args().limit)
