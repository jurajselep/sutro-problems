"""Exact two-instruction joins for observed semantic endpoint/template triples."""
from array import array
from bisect import insort
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path
import argparse
import json
import sys

WORK = Path(__file__).resolve().parent
sys.path.insert(0, str(next(WORK.parents[1].glob('attempt_0550_ub_archive_bridge_*/work'))))
from bridge import (ARCHIVE, ATTEMPTS, CELLS, TIER, graph, interfaces, rebuild,
                    score_4x4, semantics, shortest, steps, trace)
from splice import value


def key(codes):
    return array('H', codes).tobytes()


def codes(raw):
    data = array('H')
    data.frombytes(raw)
    return tuple(data)


def templates(files):
    table = defaultdict(set)
    changes = 0
    for file in files:
        try:
            prog = trace(ATTEMPTS / file)
            cuts = [state for state, _ in interfaces(prog, False)]
        except (KeyError, ValueError):
            continue
        recipes = []
        for state, (op, _, src) in zip(cuts, prog[1]):
            cell = {addr: code >> 3 for code, addr in state}
            a, *rest = sorted(cell[addr] for addr in src)
            recipes.append((op, a, rest[0] if rest else 0, value(op, [a, *rest])))
        for i, (x,y) in enumerate(zip(recipes, recipes[1:])):
            if {x[0],y[0]} != {'mul','add'} or x[3] == y[3]:
                continue
            start = key(code & ~7 for code,_ in cuts[i])
            end = key(code & ~7 for code,_ in cuts[i+2])
            table[start].add((end,x,y))
            if x[3] not in y[1:3] and y[3] not in x[1:3]:
                table[start].add((end,y,x))
                changes += 1
    return table, changes


def drop_patterns(start, x, y, target):
    """Infer all source deaths from the two endpoint semantic multisets."""
    _, a, b, z = x
    _, c, d, w = y
    if not start[a] or not start[b]:
        return
    for dx,dy in product((False,True), repeat=2):
        mid = start.copy()
        mid[a] -= dx
        mid[b] -= dy
        mid[z] += 1
        if not mid[c] or not mid[d]:
            continue
        mid[w] += 1
        ex = mid[c] - target[c]
        ey = mid[d] - target[d]
        if ex in (0,1) and ey in (0,1):
            mid[c] -= ex
            mid[d] -= ey
            if mid == target:
                yield dx,dy,ex,ey


def routes(state, op, dx, dy):
    _, a, b, z = op
    for x,y in product(
        set(q for q in state if q >> 3 == a),
        set(q for q in state if q >> 3 == b),
    ):
        charge = (x & 7) + (y & 7) + 2
        alive = list(state)
        if dx:
            alive.remove(x)
        if dy:
            alive.remove(y)
        occupancy = Counter(q & 7 for q in alive)
        for tier in range(8):
            if occupancy[tier] >= 2*tier+1:
                continue
            new = (z << 3) | tier
            next_state = alive.copy()
            insort(next_state, new)
            yield tuple(next_state), charge, (op[0],x,y,dx,dy,new)


def bridges(start, x, y, patterns):
    for dx,dy,ex,ey in patterns:
        for mid,cost,first in routes(start,x,dx,dy):
            yield mid,cost,first,routes(mid,y,ex,ey)


def physical(files, head, tail, moves, name):
    first,i = head[-1]
    last,j = tail[0]
    head_full = head + [(first,k) for k in range(i+1,len(trace(ATTEMPTS/files[first])[1])+1)]
    tail_full = [(last,k) for k in range(-1,j)] + tail
    prefix = rebuild(files,head_full,False)
    suffix = rebuild(files,tail_full,False)
    pa,pb = WORK/f'{name}-prefix.ir',WORK/f'{name}-suffix.ir'
    pa.write_text(prefix)
    pb.write_text(suffix)
    cut = len(head)-1
    live = interfaces(trace(pa),False)[cut][0].copy()
    suffix_prog = trace(pb)
    wanted = interfaces(suffix_prog,False)[j][0]
    rows = prefix.splitlines()[:cut+1]
    for op,x,y,dx,dy,z in moves:
        lhs = next(pair for pair in live if pair[0] == x)
        rhs = next(pair for pair in live if pair[0] == y)
        if dx:
            live.remove(lhs)
        if dy:
            live.remove(rhs)
        occupied = {a for _,a in live}
        dst = next(a for a in CELLS if a not in occupied and TIER[a] == (z&7)+1)
        rows.append(f'{op} {dst},{lhs[1]},{rhs[1]}')
        insort(live,(z,dst))
    assert [t for t,_ in live] == [t for t,_ in wanted]
    mapping = {b:a for (_,a),(_,b) in zip(live,wanted)}
    for tier in range(1,9):
        used = set(mapping.values())
        need = [a for a in CELLS if TIER[a] == tier and a not in mapping]
        free = [a for a in CELLS if TIER[a] == tier and a not in used]
        mapping.update(zip(need,free))
    for op,dst,src in suffix_prog[1][j:]:
        rows.append(op+' '+','.join(str(mapping[a]) for a in (dst,*src)))
    rows.append(','.join(str(mapping[a]) for a in suffix_prog[2]))
    return '\n'.join(rows)+'\n'


def run(limit, synthesize=False, exhaustive=False, classify=False):
    prior = next(ATTEMPTS.glob('attempt_0555_ub_archive_addition_form_*/work'))
    files = [str(WORK.parent/'candidate/best_4x4.ir')]
    files += [str(prior/name) for name in ('addition-24740.ir','parent-0.ir','parent-1.ir')]
    files += [f for s,f in json.loads((ARCHIVE/'census.json').read_text()) if s<=2000][:limit]
    ids, edges, skipped = graph(files)
    rev = [{} for _ in edges]
    for u, row in enumerate(edges):
        for v, link in row.items():
            rev[v][u] = link
    left, before = shortest(edges,0)
    right, after = shortest(rev,1)
    del edges, rev
    table, observed_commutations = templates(files)
    floor = defaultdict(lambda: 10**8)
    for raw,u in ids.items():
        sem = semantics(raw)
        floor[sem] = min(floor[sem],right[u])
    novel = {}
    semantic_pairs = 0
    if synthesize:
        from synthesis import all_templates
        extended, semantic_pairs = all_templates(floor)
        assert all(options <= extended[start] for start,options in table.items())
        novel = {start:options - table[start] for start,options in extended.items()}
        table = extended
    print('indexed',len(ids),len(table),'templates',sum(map(len,table.values())),flush=True)
    visited = Counter()
    best = {'any':10**8,'private':10**8,'mul-add':10**8,'add-mul':10**8}
    if synthesize:
        best['novel'] = 10**8
    if classify:
        best['private-dependent'] = 10**8
        best['private-commuting'] = 10**8
    witnesses = {}
    counts = {endpoint:Counter(q>>3 for q in codes(endpoint)) for endpoint in floor}
    patterns = {
        (sem,end,x,y):tuple(drop_patterns(counts[sem],x,y,counts[end]))
        for sem,options in table.items() for end,x,y in options
    }
    for raw,u in ids.items():
        sem = semantics(raw)
        recipes = table.get(sem, ())
        if not recipes:
            continue
        start = codes(raw)
        for end,x,y in sorted(recipes):
            order = x[0]+'-'+y[0]
            is_novel = (end,x,y) in novel.get(sem, ())
            dependent = x[3] in y[1:3]
            private_kind = 'private-dependent' if dependent else 'private-commuting'
            cap = max(best['private'],best[order],best['novel'] if is_novel else 0,
                      best[private_kind] if classify else 0)
            if not exhaustive and left[u]+floor[end]+4 > cap:
                visited['bound_pruned'] += 1
                continue
            visited['starts'] += 1
            for mid,c1,m1,stops in bridges(start,x,y,patterns[sem,end,x,y]):
                private = key(mid) not in ids
                if not exhaustive and left[u]+floor[end]+c1+2 > cap:
                    continue
                for stop,c2,m2 in stops:
                    visited['lookups'] += 1
                    v = ids.get(key(stop))
                    if v is None:
                        continue
                    visited['matched'] += 1
                    visited['private_matched'] += private
                    cost = left[u]+c1+c2+right[v]
                    kinds = ['any',order]
                    if private:
                        kinds.append('private')
                        if classify:
                            kinds.append(private_kind)
                            visited[private_kind] += 1
                        visited['private_'+order] += 1
                    if is_novel:
                        kinds.append('novel')
                        visited['novel_matched'] += 1
                    for kind in kinds:
                        if cost < best[kind]:
                            best[kind] = cost
                            witnesses[kind] = (u,v,m1,m2)
    name = f'join-{"synth-" if synthesize else ""}{limit}'
    provenance = {}
    for kind,(u,v,m1,m2) in witnesses.items():
        head,tail = steps(u,before)[::-1],steps(v,after)
        ir = physical(files,head,tail,(m1,m2),name)
        assert score_4x4(ir) == best[kind]
        (WORK/f'{name}-{kind}.ir').write_text(ir)
        provenance[kind] = dict(prefix_cost=left[u], bridge_cost=best[kind]-left[u]-right[v],
                                suffix_cost=right[v], bridge_before_line=len(head)+1,
                                prefix_edge=[files[head[-1][0]],head[-1][1]],
                                suffix_edge=[files[tail[0][0]],tail[0][1]])
        candidate = WORK.parent/'candidate/best_4x4.ir'
        if best[kind] < score_4x4(candidate.read_text()):
            candidate.write_text(ir)
    result = dict(programs=len(files)-skipped, seams=len(ids), observed_commutations=observed_commutations,
                  templates=sum(map(len,table.values())), semantic_pairs=semantic_pairs,
                  novel_templates=sum(map(len,novel.values())), counts=dict(visited),
                  optimum={k:v if k in witnesses else None for k,v in best.items()},
                  provenance=provenance,
                  moves={kind:[m1,m2] for kind,(_,_,m1,m2) in witnesses.items()}, archive_floor=left[1])
    (WORK/f'{name}.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result),flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--limit',type=int,default=0)
    parser.add_argument('--synthesize',action='store_true')
    parser.add_argument('--exhaustive',action='store_true')
    parser.add_argument('--classify',action='store_true')
    args = parser.parse_args()
    run(args.limit,args.synthesize,args.exhaustive,args.classify)
