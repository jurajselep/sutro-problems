"""Compare joint and scalar activation bounds on three-dimensional pencils."""
import json
import random
from collections import Counter
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE, = HERE.parent.parent.glob("attempt_0403_*/work/tag_spectrum.json")
STRIPE = SOURCE.with_name("stripe_tags.json")


def rank(rows):
    basis = {}
    for row in rows:
        while row:
            pivot = row.bit_length() - 1
            if pivot not in basis:
                basis[pivot] = row
                break
            row ^= basis[pivot]
    return len(basis)


def slices(mask):
    return tuple((mask >> (4 * i)) & 15 for i in range(4))


def combinations_of_three(x, y, z):
    return x, y, z, x ^ y, x ^ z, y ^ z, x ^ y ^ z


def bound(triple):
    a, b, c = map(slices, triple)
    # Rows and columns are indexed by exterior coordinate and matrix coordinate.
    # The full polarized matmul block has eight copies of this 12x12 map:
    # four inner indices, with one A->B and one B->A map per index.
    joint_rows = [first | (second << 4) | (third << 8)
                  for block in (zip((0,) * 4, c, b), zip(c, (0,) * 4, a),
                                zip(b, a, (0,) * 4))
                  for first, second, third in block]
    joint = 2 * rank(joint_rows)
    characters = combinations_of_three(*triple)
    scalar = sum(rank(slices(mask)) for mask in characters)
    return joint, scalar


def active(tags, triple):
    return sum(any((tag & mask).bit_count() % 2 for mask in triple) for tag in tags)


def main():
    import argparse
    parser = argparse.ArgumentParser()
    parser.add_argument("--extended", action="store_true")
    args = parser.parse_args()
    previous = json.loads(SOURCE.read_text())
    stripe = json.loads(STRIPE.read_text())
    cohorts = {str(row["cost"]): row["tags"] for row in previous["controls"]}
    cohorts["stripe"] = stripe
    coordinates = [1 << bit for bit in range(16)]
    triples = list(combinations(coordinates, 3))
    triples.append((18, 260, 576))  # 3x3 alternating coordinate matrices
    if args.extended:
        rng = random.Random(463)
        sparse = list(set(coordinates + [a ^ b for a, b in combinations(coordinates, 2)]))
        for population in (sparse, range(1, 1 << 16)):
            triples.extend(tuple(rng.sample(population, 3)) for _ in range(10000))
    triples = [t for t in triples if rank(t) == 3]
    strongest = None
    histogram = Counter()
    misses = Counter()
    min_slack = {}
    for triple in triples:
        joint, scalar = bound(triple)
        histogram[joint - scalar] += 1
        if strongest is None or joint - scalar > strongest["gain"]:
            strongest = dict(triple=triple, joint=joint, scalar=scalar, gain=joint - scalar)
        for name, tags in cohorts.items():
            slack = active(tags, triple) - joint
            misses[name] += slack < 0
            min_slack[name] = min(min_slack.get(name, slack), slack)
    exclusions = sum(any(active(row["tags"], t) < bound(t)[0] for t in triples)
                     for row in previous["rows"])
    result = dict(triples=len(triples), histogram=histogram, strongest=strongest,
                  violations=misses, min_slack=min_slack, fixed_routing_exclusions=exclusions)
    print(json.dumps(result, sort_keys=True))
    assert all(misses[name] == 0 for name in cohorts if name != "stripe")


if __name__ == "__main__":
    main()
