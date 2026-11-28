"""Exact binary quadratic Gauss sums of the tagged operand graphs."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import importlib.util
import json
import sys

WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parent.parent


def load(n, filename):
    return json.loads(next(ATTEMPTS.glob(f'attempt_{n:04d}_*/work/{filename}.json')).read_text())


def quadratic(n, edges, selector):
    odd = set()
    rows = [0] * n
    for u, v, tag in edges:
        if (tag & selector).bit_count() % 2:
            if u == v:
                odd.symmetric_difference_update({u})
            else:
                rows[u] ^= 1 << v
                rows[v] ^= 1 << u
    return rows, sum(1 << u for u in odd)


def parity(word):
    return word.bit_count() % 2


def form_value(rows, diagonal, word):
    value = parity(diagonal & word)
    while word:
        i = word.bit_length() - 1
        word ^= 1 << i
        value ^= parity(rows[i] & word)
    return value


def polar(rows, left, right):
    value = 0
    while left:
        bit = left & -left
        left ^= bit
        value ^= parity(rows[bit.bit_length() - 1] & right)
    return value


def gauss(rows, diagonal):
    basis = [1 << i for i in range(len(rows))]
    half_rank, sign = 0, 1
    while True:
        pair = next(((i, j) for i, j in combinations(range(len(basis)), 2)
                     if polar(rows, basis[i], basis[j])), None)
        if pair is None:
            break
        i, j = pair
        y, x = basis.pop(j), basis.pop(i)
        sign *= 1 - 2 * (form_value(rows, diagonal, x) * form_value(rows, diagonal, y))
        half_rank += 1
        for k, z in enumerate(basis):
            basis[k] = z ^ (x * polar(rows, z, y)) ^ (y * polar(rows, z, x))
    if any(form_value(rows, diagonal, x) for x in basis):
        return 2 * half_rank, 0
    return 2 * half_rank, sign * (1 << (len(rows) - half_rank))


def verify_small():
    count = 0
    for n in range(1, 6):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            graph = [(u, v, 1) for i, (u, v) in enumerate(edges) if mask >> i & 1]
            rows, _ = quadratic(n, graph, 1)
            for diagonal in range(1 << n):
                values = [form_value(rows, diagonal, x) for x in range(1 << n)]
                radicals = [x for x in range(1 << n)
                            if all(not polar(rows, x, 1 << i) for i in range(n))]
                assert gauss(rows, diagonal) == (n - (len(radicals).bit_length() - 1),
                                                  len(values) - 2 * sum(values))
                count += 1
    return count


def load_script(n, name):
    path = next(ATTEMPTS.glob(f'attempt_{n:04d}_*/work/{name}.py'))
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.dont_write_bytecode = True
    spec.loader.exec_module(module)
    return module


def inspect(name, edges, selectors=range(1, 16)):
    n = 1 + max(max(u, v) for u, v, _ in edges)
    results = []
    for selector in selectors:
        rank, total = gauss(*quadratic(n, edges, selector))
        sign = (total > 0) - (total < 0)
        results.append(dict(selector=selector, rank=rank, gauss=total, sign=sign,
                            rejects=rank < 32 or (rank == 32 and sign < 0)))
    print(name, len(edges), n, dict(Counter((r['rank'], r['sign']) for r in results)),
          'Witt-only rejections', [r['selector'] for r in results if r['rank'] == 32 and r['rejects']],
          flush=True)
    return dict(name=name, edges=edges, directions=n, results=results)


def main():
    source = load_script(338, 'pfaffian_probe')
    _, classical = source.target_and_classical()
    results = [inspect('classical', classical)]
    assert all(r['rank'] == 32 and r['sign'] == 1 for r in results[0]['results'])
    elliptic = [(u, v, 1) for u, v in combinations(range(4), 2)]
    elliptic.extend((u, u + 1, 1) for u in range(4, 32, 2))
    results.append(inspect('K4 plus 14 isolated edges', elliptic, [1]))
    assert results[1]['results'][0]['rejects'] and results[1]['results'][0]['rank'] == 32

    archive = load(262, 'counterexamples')
    cases = [*archive['rank_only_counterexamples'], archive['fresh_rank_only_counterexample']]
    cases.extend(c for c in load(324, 'counterexamples') if 'split_vertex' in c)
    for case in cases:
        results.append(inspect(case.get('archive', case.get('source')), case['edges']))
    results.append(inspect('0390 rewired', load(390, 'rewired_counterexample')['edges']))
    sys.path.insert(0, str(Path(source.__file__).parent))
    spread = load_script(338, 'spread_probe')
    for case in load(338, 'spread_results'):
        results.append(inspect(case['name'], spread.spread_graph(case['planes'])))
    (WORK / 'witt_results.json').write_text(json.dumps(results, indent=2) + '\n')
    print('exhaustive tiny quadratic forms checked:', verify_small())


if __name__ == '__main__':
    main()
