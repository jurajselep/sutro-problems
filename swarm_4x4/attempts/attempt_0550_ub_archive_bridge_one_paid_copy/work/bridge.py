"""Find any payable COPY between an archive shortest prefix and an archive shortest suffix."""
from array import array
from collections import defaultdict
from heapq import heappop, heappush
from pathlib import Path
import argparse
import json
import sys

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parents[1].glob("attempt_0548_ub_archive_paths_*/work"))))
from paths import ARCHIVE, ATTEMPTS, CELLS, TIER, interfaces, rebuild, score_4x4, trace


def graph(files):
    ids, edges = {}, [{}, {}]
    skipped = 0
    for n, path in enumerate(files):
        try:
            prog = trace(ATTEMPTS / path)
            states = interfaces(prog, False)
        except (KeyError, ValueError):
            skipped += 1
            continue
        u = 0
        for k, (state, _) in enumerate(states):
            key = array("H", (t for t, _ in state)).tobytes()
            v = ids.setdefault(key, len(edges))
            if v == len(edges):
                edges.append({})
            w = sum(TIER[a] for a in prog[1][k-1][2]) if k else 0
            if v not in edges[u] or w < edges[u][v][0]:
                edges[u][v] = (w,n,k-1)
            u = v
        w = sum(TIER[a] for a in prog[2])
        if 1 not in edges[u] or w < edges[u][1][0]:
            edges[u][1] = (w,n,len(prog[1]))
    return ids, edges, skipped


def shortest(edges, source):
    dist = [10**8]*len(edges)
    dist[source] = 0
    prev = [None]*len(edges)
    queue = [(0,source)]
    while queue:
        cost,u = heappop(queue)
        if cost != dist[u]:
            continue
        for v,(w,n,k) in edges[u].items():
            new = cost+w
            if new < dist[v]:
                dist[v] = new
                prev[v] = (u,n,k)
                heappush(queue,(new,v))
    return dist,prev


def steps(node,links):
    out = []
    while links[node] is not None:
        node,n,k = links[node]
        out.append((n,k))
    return out


def witness(files, head, tail, old, new):
    left, lstep = head[-1]
    right, rstep = tail[0]
    head_cut = len(head)-1
    head_full = head + [(left,k) for k in range(lstep+1,len(trace(ATTEMPTS/files[left])[1])+1)]
    tail_full = [(right,k) for k in range(-1,rstep)] + tail
    prefix = rebuild(files, head_full, False)
    suffix = rebuild(files, tail_full, False)
    # Reconstruct the physical layouts assigned by each shortest path.
    pa, pb = WORK/"prefix.ir", WORK/"suffix.ir"
    pa.write_text(prefix)
    pb.write_text(suffix)
    left_state = interfaces(trace(pa),False)[head_cut][0]
    right_prog = trace(pb)
    right_state = interfaces(right_prog,False)[rstep][0]
    source = next(a for tag,a in left_state if tag == old)
    live = {a for _,a in left_state}
    dest = next(a for a in CELLS if a not in live and TIER[a] == (new&7)+1)
    moved = sorted((new,dest) if a==source else (t,a) for t,a in left_state)
    assert [t for t,_ in moved] == [t for t,_ in right_state]
    mapping = {b:a for (_,a),(_,b) in zip(moved,right_state)}
    used = set(mapping.values())
    for tier in range(1,9):
        free = [a for a in CELLS if TIER[a]==tier and a not in used]
        need = [a for a in CELLS if TIER[a]==tier and a not in mapping]
        assert len(free) == len(need)
        mapping.update(zip(need,free))
    rows = prefix.splitlines()[:head_cut+1] + [f"copy {dest},{source}"]
    def emit(xs):
        return ",".join(str(mapping[a]) for a in xs)
    for op,dst,srcs in right_prog[1][rstep:]:
        rows.append(op+" "+emit([dst,*srcs]))
    rows.append(emit(right_prog[2]))
    return "\n".join(rows)+"\n"


LOW = 0 if sys.byteorder == "little" else 1
NO_TIER = bytes(i&248 for i in range(256))


def semantics(key):
    copy = bytearray(key)
    copy[LOW::2] = copy[LOW::2].translate(NO_TIER)
    return bytes(copy)


def run(limit, cap):
    files = [p for s,p in json.loads((ARCHIVE/"census.json").read_text()) if s<=cap][:limit]
    ids, edges, skipped = graph(files)
    reverse = [{} for _ in edges]
    for u, neighbors in enumerate(edges):
        for v, weight in neighbors.items():
            reverse[v][u] = weight
    left, before = shortest(edges,0)
    right, after = shortest(reverse,1)
    base = left[1]
    del edges, reverse
    floor = {}
    for key,u in ids.items():
        sem = semantics(key)
        floor[sem] = min(floor.get(sem,10**8),right[u])
    print("indexed",len(files)-skipped,"programs;",len(ids),"seams;",len(floor),"semantic groups; free optimum",base,flush=True)
    candidate = WORK.parent/"candidate/best_4x4.ir"
    best = score_4x4(candidate.read_text())
    verified = False
    expandable = matches = queries = 0
    for key,u in ids.items():
        bound = left[u]+floor[semantics(key)]
        if bound+1 >= best and verified:
            continue
        expandable += 1
        values = array("H")
        values.frombytes(key)
        for i,old in enumerate(values):
            charge = (old&7)+1
            if (i and values[i-1]==old) or (verified and bound+charge>=best):
                continue
            for tier in range(8):
                new = (old&~7)|tier
                if new == old:
                    continue
                # Change the tier and restore sorted order among equivalent values.
                ordered = bytearray(key)
                j = i
                while j and values[j-1]>new:
                    ordered[2*j:2*j+2] = key[2*j-2:2*j]
                    j -= 1
                while j+1<len(values) and values[j+1]<new:
                    ordered[2*j:2*j+2] = key[2*j+2:2*j+4]
                    j += 1
                ordered[2*j+LOW] = new & 255
                ordered[2*j+1-LOW] = new >> 8
                v = ids.get(bytes(ordered))
                queries += 1
                if v is None:
                    continue
                matches += 1
                cost = left[u]+charge+right[v]
                if verified and cost>=best:
                    continue
                head,tail = steps(u,before)[::-1],steps(v,after)
                ir = witness(files,head,tail,old,new)
                assert score_4x4(ir)==cost
                if not verified:
                    print("verified paid-copy control",cost,flush=True)
                    (WORK/"control-bridge.ir").write_text(ir)
                    verified = True
                if cost<best:
                    best=cost
                    candidate.write_text(ir)
                    evidence=dict(cost=cost,old=old,new=new,head=[(files[n],k) for n,k in head],tail=[(files[n],k) for n,k in tail])
                    (WORK/"winner.json").write_text(json.dumps(evidence))
                    print("strict improvement",cost,flush=True)
    summary=dict(programs=len(files)-skipped,skipped=skipped,seams=len(ids),semantic_groups=len(floor),
                 best=best,free_path_cost=base,expanded_states=expandable,lookups=queries,matches=matches,verified=verified)
    print(json.dumps(summary),flush=True)
    (WORK/f"summary-{limit}-{cap}.json").write_text(json.dumps(summary))


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--limit",type=int,default=24740)
    p.add_argument("--cap",type=int,default=2000)
    a=p.parse_args()
    run(a.limit,a.cap)
