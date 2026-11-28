"""Exhaustive small-window check of full-trace constraint dominance."""
from collections import Counter
import random

from cutset_profiles import graph, ready_path
from frontier_profiles import WORK, dominates, ea, profiles
from joint_profiles import cuts, maximal


def brute(pg, left, right):
    def visit(order, done, remaining):
        if not remaining:
            yield order
        for k in remaining:
            if all(v < 32 or v-32 in done for v in pg.ops[k].srcs):
                yield from visit(order+(k,), done | {k}, remaining-{k})

    return visit((), set(range(left)), set(range(left,right)))


def main():
    pg, address = ea.parse_ir_to_ssa((WORK/"control.ir").read_text())
    life = ea.extract_liveness_and_cliques(pg)
    tiers = [ea.addr_cost(address[v]) for v in range(life[0])]
    total = Counter()
    for left,right in [(0,5),(9,15),(15,22),(18,25),(26,33),(36,43),(46,53),
                       (56,64),(69,76),(77,84),(93,100),(105,112),(130,137)]:
        rng = random.Random(251)
        retained, stats = profiles(pg,life,tiers,left,right,4096,right-left,rng,0)
        assert stats[-1] == 0
        pfx = tuple(range(left))
        sfx = tuple(range(right,len(pg.ops)))

        def full_profile(local):
            return maximal(cuts(pg, pfx+local+sfx))

        retained_profiles = {tuple(full_profile(order)) for order in retained}
        checked = 0
        reference_cuts = set()
        unrestricted_graph = graph(pg, life, left, right, right-left)
        for order in brute(pg,left,right):
            direct_cuts = list(cuts(pg,pfx+order+sfx))
            reference_cuts.update(direct_cuts[left:right+1])
            target = tuple(maximal(direct_cuts))
            assert target in retained_profiles or any(dominates(p, target) for p in retained_profiles), (left,right,order)
            checked += 1
        assert reference_cuts == set(unrestricted_graph[1].values())
        restricted = graph(pg,life,left,right,2)
        original = list(cuts(pg,pfx+tuple(range(left,right))+sfx))
        winning_order, _ = ready_path(restricted,set(original[left:right+1]))
        assert winning_order is not None
        total.update(orders=checked, representatives=len(retained))
        print(left,right,"orders",checked,"representatives",len(retained),"stats",stats)
    print("total",dict(total))


if __name__ == "__main__":
    main()
