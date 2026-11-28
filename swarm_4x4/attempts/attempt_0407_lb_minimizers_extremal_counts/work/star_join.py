"""Refine the remaining aggregate profile by character-local branch capacity."""
from collections import Counter
from itertools import combinations_with_replacement, combinations, product



def degree_profile(tags):
    return tuple(sorted(sum((tag & f).bit_count() % 2 for tag in tags)
                        for f in range(1, 16)))


def main():
    stars = Counter(degree_profile(tags)
                    for tags in combinations_with_replacement(range(16), 4))
    survivors = []
    for profile, count in sorted(stars.items()):
        # Degree-four visibility shortage alone consumes part of the
        # global star slack (c=1, one degree-four direction).
        lost = profile.count(0)
        if lost > 1:
            continue
        for extra_sizes in ((2, 2, 1, 1, 1), (3, 2, 1, 1, 1)):
            spare = 8 - sum(extra_sizes)
            if lost > spare:
                continue
            checked = feasible = 0
            for indices in set(tuple(profile[i] for i in chosen)
                               for chosen in combinations(range(15), 5)):
                for a in set(indices):
                    for b in set(indices[indices.index(a)+1:]) | set(indices[:indices.index(a)]):
                        tail = list(indices)
                        tail.remove(a)
                        tail.remove(b)
                        major_and_near = [a, b, *tail]
                        for e in product(*(range(size//2+1) for size in extra_sizes[:2])):
                            nullity = [size-2*slack for size, slack in zip(
                                extra_sizes, (*e, 0, 0, 0))]
                            branch = sum(max(0, d-2) for d, j in zip(major_and_near, nullity) if j)
                            maximum = 6*sum(e) + 2*(2*sum(nullity)+branch)
                            checked += 1
                            if maximum >= 40:
                                feasible += 1
                                survivors.append((profile, extra_sizes, major_and_near, nullity, maximum))
            print(profile, "multiplicity", count, "excess", extra_sizes, "cases", checked,
                  "feasible", feasible)
    print("total placements retained:", len(survivors))
    print("first witness:", next(iter(survivors), None))


if __name__ == "__main__":
    main()
