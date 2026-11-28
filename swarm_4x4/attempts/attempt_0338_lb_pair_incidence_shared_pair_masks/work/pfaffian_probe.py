"""Symbolic GF(2) principal-Pfaffian spans, with exact dual certificates."""
from functools import cache
from itertools import combinations, permutations
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
VARIABLES = tuple(1 << (5 * i) for i in range(4))
ONE = frozenset({0})


def toggle(terms, term):
    if term in terms:
        terms.remove(term)
    else:
        terms.add(term)


def multiply(left, right):
    result = set()
    for a in left:
        for b in right:
            toggle(result, a + b)
    return frozenset(result)


def product(factors):
    result = ONE
    for factor in factors:
        result = multiply(result, factor)
    return result


@cache
def linear(tag):
    return frozenset(v for i, v in enumerate(VARIABLES) if tag >> i & 1)


@cache
def positions(degree):
    return {a + (b << 5) + (c << 10) + ((degree - a - b - c) << 15): i
            for i, (a, b, c) in enumerate(
                (a, b, c) for a in range(degree + 1)
                for b in range(degree - a + 1)
                for c in range(degree - a - b + 1))}


def encode(poly, degree):
    index = positions(degree)
    return sum(1 << index[m] for m in poly)


class Span:
    def __init__(self, degree):
        self.degree = degree
        self.rows = {}

    def reduce(self, word):
        for pivot in sorted(self.rows, reverse=True):
            if word >> pivot & 1:
                word ^= self.rows[pivot][0]
        return word

    def insert(self, poly):
        word = encode(poly, self.degree)
        while word:
            pivot = word.bit_length() - 1
            if pivot not in self.rows:
                self.rows[pivot] = (word, poly)
                return
            word ^= self.rows[pivot][0]

    def generators(self):
        return [poly for _, poly in self.rows.values()]

    def separator(self, poly):
        remainder = self.reduce(encode(poly, self.degree))
        if not remainder:
            return []
        mask = 1 << (remainder.bit_length() - 1)
        for pivot, (row, _) in sorted(self.rows.items()):
            if (mask & row).bit_count() % 2:
                mask ^= 1 << pivot
        assert all((word & mask).bit_count() % 2 == 0 for word, _ in self.rows.values())
        assert (encode(poly, self.degree) & mask).bit_count() % 2
        return [monomial for monomial, i in positions(self.degree).items() if mask >> i & 1]


def adjacency(edges, size):
    graph = [dict() for _ in range(size)]
    for i, j, t in edges:
        assert i != j
        combined = graph[i].get(j, 0) ^ t
        if combined:
            graph[i][j] = graph[j][i] = combined
        elif j in graph[i]:
            del graph[i][j], graph[j][i]
    return graph


def components(graph):
    unseen = set(range(len(graph)))
    while unseen:
        stack = [min(unseen)]
        component = []
        unseen.remove(stack[0])
        while stack:
            v = stack.pop()
            component.append(v)
            new = unseen.intersection(graph[v])
            unseen.difference_update(new)
            stack.extend(sorted(new))
        yield sorted(component)


def local_spans(graph, vertices):
    neighbors = [[(j, linear(graph[v][w])) for j, w in enumerate(vertices)
                  if w in graph[v]] for v in vertices]

    @cache
    def pf(mask):
        if not mask:
            return ONE
        first = mask & -mask
        remainder = mask ^ first
        poly = set()
        for j, factor in neighbors[first.bit_length() - 1]:
            if remainder >> j & 1:
                poly.symmetric_difference_update(multiply(factor, pf(remainder ^ (1 << j))))
        return frozenset(poly)

    spans = {}
    for mask in range(1 << len(vertices)):
        count = mask.bit_count()
        if count % 2:
            continue
        degree = count // 2
        poly = pf(mask)
        if poly:
            if degree not in spans:
                spans[degree] = Span(degree)
            spans[degree].insert(poly)
    return {degree: span.generators() for degree, span in spans.items()}


def global_span(graph, degree):
    locals_ = [local_spans(graph, c) for c in components(graph)]
    remaining = sum(max(spans) for spans in locals_)
    active = {0: [ONE]}
    for local in locals_:
        remaining -= max(local)
        next_spans = {}
        for i, old in active.items():
            for j, new in local.items():
                k = i + j
                if k > degree or k + remaining < degree:
                    continue
                if k not in next_spans:
                    next_spans[k] = Span(k)
                for a in old:
                    for b in new:
                        next_spans[k].insert(multiply(a, b))
        active = {k: span.generators() for k, span in next_spans.items()}
    span = Span(degree)
    for poly in active.get(degree, []):
        span.insert(poly)
    return span


def target_and_classical():
    source = ROOT / 'candidate/lean/Matmul4x4/Proofs/LeafCharacterInverses.lean'
    text = source.read_text().split('private def formRows', 1)[1].split('private def inverseCols', 1)[0]
    rows = [list(map(int, row.split(', '))) for row in re.findall(r'#\[([0-9, ]+)\]', text)]
    assert len(rows) == 16 and all(len(row) == 32 for row in rows)
    edges = []
    for i, j in combinations(range(32), 2):
        tag = sum(((rows[1 << k][i] >> j) & 1) << k for k in range(4))
        assert all(((row[i] >> j) & 1) == (tag & f).bit_count() % 2
                   for f, row in enumerate(rows))
        if tag:
            edges.append((i, j, tag))
    graph = adjacency(edges, 32)
    blocks = list(components(graph))
    assert len(blocks) == 4 and all(len(block) == 8 for block in blocks)
    block_tags = []
    for block in blocks:
        left = [v for v in block if v < 16]
        right = [v for v in block if v >= 16]
        assert len(left) == len(right) == 4
        assert all(set(graph[v]).issubset(right) for v in left)
        assert all(set(graph[v]).issubset(left) for v in right)
        block_tags.append([[graph[i].get(j, 0) for j in right] for i in left])
    assert all(tags == block_tags[0] for tags in block_tags)
    tags = block_tags[0]
    determinant = set()
    for perm in permutations(range(4)):
        determinant.symmetric_difference_update(
            product(linear(tags[i][j]) for i, j in enumerate(perm)))
    return frozenset(4 * m for m in determinant), edges


def rank(columns):
    pivots = {}
    for word in columns:
        while word:
            bit = word.bit_length() - 1
            if bit not in pivots:
                pivots[bit] = word
                break
            word ^= pivots[bit]
    return len(pivots)


def test(name, edges, size, target):
    graph = adjacency(edges, size)
    ranks = [rank(sum(1 << j for j, t in row.items() if (t & f).bit_count() % 2)
                  for row in graph) for f in range(1, 16)]
    assert min(ranks) >= 32
    span = global_span(graph, 16)
    witness = span.separator(target)
    result = dict(name=name, products=len(edges), directions=size, ranks=ranks,
                  pfaffian_span_dimension=len(span.rows), separator=witness)
    print(json.dumps(result), flush=True)
    return result


def main():
    target, classical = target_and_classical()
    results = [test('classical', classical, 32, target)]
    assert not results[0]['separator']
    archive = json.loads(next(ROOT.parent.glob('attempt_0262*/work/counterexamples.json')).read_text())
    cases = [*archive['rank_only_counterexamples'], archive['fresh_rank_only_counterexample']]
    cases.extend(c for c in json.loads(next(ROOT.parent.glob(
        'attempt_0324*/work/counterexamples.json')).read_text()) if c.get('split_vertex') is not None)
    for case in cases:
        edges = case['edges']
        results.append(test(case.get('archive', case.get('source')), edges,
                            1 + max(max(i, j) for i, j, _ in edges), target))
    (ROOT / 'work/pfaffian_results.json').write_text(json.dumps(results, indent=2) + '\n')


if __name__ == '__main__':
    main()
