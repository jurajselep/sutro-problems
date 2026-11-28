"""Disjoint finalization-window read bounds over F2."""
from collections import Counter
from pathlib import Path
import csv
import sys

WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parents[1]
sys.path.insert(0, str(next(ATTEMPTS.glob('attempt_0120_*/work'))))
from residual_probe import build, form_rank, rank_mod, reduction, support_floor


def window(states, args, kinds, dsts, quad, ends, start, stop):
    residual = dict.fromkeys(states[start].values(), 0)
    fresh = {}
    actual = Counter()
    ports = set()
    for t in range(start + 1, stop + 1):
        for v, a in args[t]:
            if quad[v]:
                actual[a] += 1
                if v <= start:
                    ports.add((a, v))
        if kinds[t] == 'mul':
            residual[t] = quad[t]
            if quad[t]:
                fresh[t] = (dsts[t], quad[t])
        else:
            residual[t] = 0
            for v, _ in args[t]:
                residual[t] ^= residual[v]
    groups = {}
    for t in sorted(v for v in ends if start < v <= stop):
        q = quad[t] ^ residual[t]
        groups.setdefault(form_rank(q), []).append((t, q))
        assert rank_mod([quad[v] for _, v in ports], [q]) == 0
    boundary = [(a, quad[v]) for a, v in states[start].items() if quad[v]]
    return boundary, fresh, groups, actual


def floor(boundary, fresh, targets, pays, deadlines):
    # A source still needs a first read after birth, and so is unavailable
    # for an output finalized at or before that birth.
    occurrences = [(0, a, q) for a, q in boundary]
    occurrences += [(v, a, q) for v, (a, q) in fresh.items()]
    charged = [(v, q) for v, a, q in occurrences if pays(a)]
    free = [(v, q) for v, a, q in occurrences if not pays(a)]
    must = set()
    solo = 0
    for stop, forms in targets.items():
        eligible = [i for i, (v, _) in enumerate(charged) if not deadlines or v < stop]
        proj = reduction(q for v, q in free if not deadlines or v < stop)
        vectors = [proj(charged[i][1]) for i in eligible]
        want = [proj(q) for q in forms]
        assert rank_mod(vectors, want) == 0
        for position, i in enumerate(eligible):
            if rank_mod(vectors[:position] + vectors[position+1:], want):
                must.add(i)
        solo = max(solo, support_floor(vectors, want)[0])
    return max(len(must), solo)


def probe(path):
    score, states, args, kinds, dsts, quad, ends = build(path)
    cuts = [0, *sorted(ends)]
    rows = []
    for i, start in enumerate(cuts[:-1]):
        for j, stop in enumerate(cuts[i+1:], i + 1):
            boundary, fresh, groups, actual = window(states, args, kinds, dsts, quad, ends, start, stop)
            ranked = sorted(groups.items())
            targets = {v: [quad[v]] for _, group in ranked for v, _ in group}
            targets[stop + 1] = [q for forms in targets.values() for q in forms]
            for s in (0, 1, 4, 9, 16, 25):
                for side in ('cheap', 'expensive') if s else ('expensive',):
                    pays = lambda a: (a <= s) == (side == 'cheap')
                    pooled = floor(boundary, fresh, {stop+1: targets[stop+1]}, pays, False)
                    timed = floor(boundary, fresh, targets, pays, True)
                    count = sum(n for a, n in actual.items() if pays(a))
                    assert pooled <= timed <= count
                    rows.append(dict(file=path.name, score=score, start=i, stop=j, threshold=s,
                                     side=side, ranks=' '.join(f'{r}:{len(g)}' for r,g in ranked),
                                     pooled=pooled, deadline=timed, actual=count))
    for s, side in sorted({(r['threshold'], r['side']) for r in rows}):
        index = {(r['start'], r['stop']): r for r in rows
                 if (r['threshold'], r['side']) == (s, side)}
        best = {'pooled': [(0, [])], 'deadline': [(0, [])]}
        for method in best:
            for j in range(1, 17):
                best[method].append(max((n + index[i,j][method], chain + [j])
                                        for i, (n, chain) in enumerate(best[method])))
        print(path.name, score, s, side, 'one window', index[0,16]['pooled'],
              'partition', best['pooled'][-1], 'deadlines', best['deadline'][-1],
              'actual', index[0,16]['actual'], flush=True)
    return rows


if __name__ == '__main__':
    rows = [r for p in sys.argv[1:] for r in probe(Path(p))]
    with (WORK / 'windows.csv').open('w') as f:
        writer = csv.DictWriter(f, fieldnames=list(rows[0]))
        writer.writeheader()
        writer.writerows(rows)
