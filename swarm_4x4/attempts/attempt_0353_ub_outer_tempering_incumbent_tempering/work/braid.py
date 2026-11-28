"""Exact-color neutral paths with simultaneous add timing and input-route edits."""
from collections import Counter, deque
from pathlib import Path
import random
import sys
import time

from packet import edits, build_relays, lower, routes, signature
from exact_alloc import parse_ir_to_ssa, solve_tier_exact, emit_ir_from_ssa, verify_and_score_ir

def search(control_file, source_files, output, seconds):
    control,_ = parse_ir_to_ssa(control_file.read_text())
    old_math,old_routes = signature(control),routes(control)
    rng = random.Random(353)
    end = time.monotonic()+seconds
    best = min(verify_and_score_ir(p.read_text()) for p in source_files)
    frontier = deque()
    saved = set()
    for p in source_files:
        pg,_ = parse_ir_to_ssa(p.read_text())
        key = (tuple(pg.ops),pg.outputs)
        if key not in saved:
            frontier.append(pg)
            saved.add(key)
    visited = set(saved)
    checked = Counter()
    budget = 420
    while time.monotonic()<end and frontier:
        pg = frontier.popleft()
        move,choices,defs,consumers,origins = edits(pg)
        relevant = {owner for owner,(old,new) in enumerate(zip(old_routes,routes(pg))) if old!=new}
        targets = [r for r in choices if origins[r[2]] in relevant]
        relays = list(build_relays(pg,consumers,origins))
        for trial in range(budget):
            if time.monotonic()>=end:
                break
            r = rng.randrange(6)
            if r==0:
                primary, redirects, relay = rng.choice(move), (), None
            elif r==1:
                primary, redirects, relay = None, (rng.choice(choices),), None
            elif r==2:
                primary, redirects, relay = None, (), rng.choice(relays)
            elif r==3:
                primary = rng.choice(move)
                candidates = [c for c in choices if abs(defs[c[0]]-primary[0])<=12]
                redirects = (rng.choice(candidates or choices),)
                relay = None
            else:
                primary = rng.choice(move) if r==5 else None
                c = rng.choice(targets or choices)
                adjacents = [b for b in choices if 0 < abs(defs[b[0]]-defs[c[0]]) <= 15]
                redirects = (c,rng.choice(adjacents or choices))
                relay = None
            try:
                trial_pg = lower(pg,primary,redirects,relay)
            except KeyError:
                continue
            key = (tuple(trial_pg.ops),trial_pg.outputs)
            if key in visited:
                continue
            visited.add(key)
            assignment,score,exact = solve_tier_exact(trial_pg,max_tier=7,cutoff=best,time_limit=.4)
            checked["allocated"] += 1
            if not assignment:
                continue
            if signature(trial_pg)==old_math or routes(trial_pg)==old_routes:
                checked["filtered"] += 1
                continue
            if score < best:
                ir = emit_ir_from_ssa(trial_pg,assignment)
                assert score==verify_and_score_ir(ir)
                output.write_text(ir)
                best = score
                print("best",best,exact,dict(checked),flush=True)
            frontier.append(trial_pg)
            checked["retained"] += 1
        if not frontier and pg:
            frontier.append(pg)
    print("DONE",best,dict(checked),"unexplored",len(frontier),flush=True)

if __name__ == "__main__":
    search(Path(sys.argv[1]),list(map(Path,sys.argv[4:])),Path(sys.argv[2]),float(sys.argv[3]))
