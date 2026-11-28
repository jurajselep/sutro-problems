"""Shortest archive paths joined by a discarded live obligation or an extra forked copy."""
from array import array
import argparse
import json
from pathlib import Path
import sys

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parents[1].glob("attempt_0550_ub_archive_bridge_*/work"))))
from bridge import ARCHIVE, ATTEMPTS, CELLS, TIER, graph, interfaces, rebuild, score_4x4, shortest, steps, trace


def emit_bridge(files, head, tail, extra, fork, drop_address=None, scratch=WORK):
    left, left_end = head[-1]
    right, right_start = tail[0]
    head_full = head + [(left,k) for k in range(left_end+1,len(trace(ATTEMPTS/files[left])[1])+1)]
    tail_full = [(right,k) for k in range(-1,right_start)] + tail
    prefix = rebuild(files,head_full,False)
    suffix = rebuild(files,tail_full,False)
    a, b = scratch/"prefix.ir", scratch/"suffix.ir"
    a.write_text(prefix)
    b.write_text(suffix)
    cut = len(head)-1
    rows = prefix.splitlines()[:cut+1]
    live = interfaces(trace(a),False)[cut][0].copy()
    prog = trace(b)
    need = interfaces(prog,False)[right_start][0]
    if fork:
        _, source = min((TIER[p],p) for t,p in live if t>>3 == extra>>3)
        occupied = {p for _,p in live}
        dest = next(a for a in CELLS if a not in occupied and TIER[a]==1+(extra&7))
        rows.append(f"copy {dest},{source}")
        live.append((extra,dest))
        live.sort()
    else:
        live.remove(next(x for x in live if x[0]==extra and (drop_address is None or x[1] == drop_address)))
    assert [t for t,_ in live] == [t for t,_ in need]
    mapping = {b:a for (_,a),(_,b) in zip(live,need)}
    used = set(mapping.values())
    for tier in range(1,9):
        free = [a for a in CELLS if TIER[a]==tier and a not in used]
        unbound = [a for a in CELLS if TIER[a]==tier and a not in mapping]
        assert len(free)==len(unbound)
        mapping.update(zip(unbound,free))
    def renamed(items):
        return ",".join(str(mapping[a]) for a in items)
    for op,dest,sources in prog[1][right_start:]:
        rows.append(op+" "+renamed([dest,*sources]))
    rows.append(renamed(prog[2]))
    return "\n".join(rows)+"\n"


def main(limit):
    files = [p for s,p in json.loads((ARCHIVE/"census.json").read_text()) if s<=2000][:limit]
    ids, edges, skipped = graph(files)
    reverse = [{} for _ in edges]
    for u, neighbors in enumerate(edges):
        for v, weight in neighbors.items():
            reverse[v][u] = weight
    left,before = shortest(edges,0)
    right,after = shortest(reverse,1)
    del reverse,edges
    records = {}
    pairs = forks = 0
    print("built graph from",len(files)-skipped,"programs",flush=True)
    for key,big in ids.items():
        codes = array("H")
        codes.frombytes(key)
        for j,extra in enumerate(codes):
            if j and codes[j-1]==extra:
                continue
            small = ids.get(key[:2*j]+key[2*j+2:])
            if small is None:
                continue
            pairs += 1
            drop = left[big]+right[small]
            if "drop" not in records or drop<records["drop"][0]:
                records["drop"] = (drop,big,small,extra)
            alternatives = [tag for ix,tag in enumerate(codes) if ix!=j and tag>>3==extra>>3]
            if not alternatives:
                continue
            forks += 1
            fork = left[small] + 1+(min(alternatives)&7) + right[big]
            if "fork" not in records or fork<records["fork"][0]:
                records["fork"] = (fork,small,big,extra)
    summary = dict(programs=len(files)-skipped,skipped=skipped,states=len(ids),drop_transitions=pairs,
                   fork_transitions=forks,free_path_score=left[1])
    candidate = WORK.parent/"candidate/best_4x4.ir"
    for name,(cost,u,v,extra) in records.items():
        head, tail = steps(u,before)[::-1], steps(v,after)
        ir = emit_bridge(files,head,tail,extra,name=="fork")
        assert score_4x4(ir)==cost
        (WORK/f"{name}-{limit}.ir").write_text(ir)
        if cost < score_4x4(candidate.read_text()):
            candidate.write_text(ir)
        summary[name] = cost
    print(json.dumps(summary),flush=True)
    (WORK/f"result-{limit}.json").write_text(json.dumps(summary))


if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("--limit",type=int,default=24740)
    main(p.parse_args().limit)
