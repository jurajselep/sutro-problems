"""Seeded rank-only search near both archived pairings at (P,D)=(38,46)."""
from collections import Counter
from math import exp
from pathlib import Path
from random import Random
import json

from replay_controls import CHARACTERS, remainder, visible

WORK = Path(__file__).resolve().parent
CANDIDATE_VERTICES = 46
SEED = 262


def ranks(edges):
    result = []
    for f in CHARACTERS:
        rows = [0] * CANDIDATE_VERTICES
        for i, j, tag in edges:
            if visible(f, tag):
                rows[i] ^= 1 << j
                rows[j] ^= 1 << i
        pivots = {}
        for row in rows:
            residual = remainder(row, pivots)
            if residual:
                pivots[residual.bit_length() - 1] = residual
        result.append(len(pivots))
    return result


def valid(edges):
    pairs = {(i, j) for i, j, _ in edges}
    return (len(pairs) == 38 and all(i < j for i, j in pairs)
            and len({v for pair in pairs for v in pair}) == CANDIDATE_VERTICES)


def add_edge(rng, edges):
    while True:
        i, j = sorted(rng.sample(range(CANDIDATE_VERTICES), 2))
        if all((i, j) != (u, v) for u, v, _ in edges):
            edges.append((i, j, rng.randrange(1, 16)))
            return


def starting_point(rng, archived):
    while True:
        merge = dict(zip(range(CANDIDATE_VERTICES, 50),
                         rng.sample(range(CANDIDATE_VERTICES), 4)))
        edges = [(*sorted((merge.get(i, i), merge.get(j, j))), tag)
                 for i, j, tag in archived]
        add_edge(rng, edges)
        add_edge(rng, edges)
        if valid(edges):
            return edges


def mutate(rng, edges):
    changed = list(edges)
    k = rng.randrange(len(changed))
    i, j, tag = changed[k]
    operation = rng.randrange(3)
    if operation == 0:
        tag = rng.randrange(1, 16)
    elif operation == 1:
        i = rng.randrange(CANDIDATE_VERTICES)
    else:
        j = rng.randrange(CANDIDATE_VERTICES)
    changed[k] = min(i, j), max(i, j), tag
    return changed


def objective(character_ranks):
    return sum(max(0, 32 - r) ** 2 for r in character_ranks)


def main():
    rng = Random(SEED)
    controls = json.loads((WORK / "counterexamples.json").read_text())["rank_only_counterexamples"]
    best = None
    evaluated = 0
    for restart in range(12):
        edges = starting_point(rng, controls[restart % len(controls)]["edges"])
        score = objective(ranks(edges))
        for step in range(1800):
            changed = mutate(rng, edges)
            if not valid(changed):
                continue
            measured = ranks(changed)
            evaluated += 1
            new = objective(measured)
            if best is None or best[0] > new:
                best = new, changed, measured
            if new == 0:
                break
            temperature = 0.35 + 3.5 * (1 - step / 1800)
            if new <= score or rng.random() < exp((score - new) / temperature):
                edges, score = changed, new
        if best[0] == 0:
            break
    score, edges, measured = best
    stars = [[] for _ in range(CANDIDATE_VERTICES)]
    for i, j, tag in edges:
        stars[i].append(tag)
        stars[j].append(tag)
    summary = dict(seed=SEED, evaluated=evaluated, objective=score, ranks=measured, edges=edges,
                   products=len(edges), directions=len(stars),
                   tag_multiplicities=sorted(Counter(tag for _, _, tag in edges).items()),
                   star_multiplicities=sorted(Counter(tuple(sorted(s)) for s in stars).items()),
                   support_sizes=[sum(any(visible(f, t) for t in s) for s in stars) for f in CHARACTERS])
    (WORK / "rank_only_38_46.json").write_text(json.dumps(summary, indent=2) + "\n")
    print("Evaluated", evaluated, "best squared rank deficit", score, "ranks", measured)


if __name__ == "__main__":
    main()
