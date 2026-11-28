"""Maximum matching in an anonymous relaxation of exact-operand births."""
from rows import enumerate_rows


def match(demands, supplies):
    """Return maximum matching and a Hall witness via alternating reachability."""
    owner = {}
    def augment(use, seen):
        for event, kinds in enumerate(supplies):
            if demands[use] not in kinds or event in seen:
                continue
            seen.add(event)
            if event not in owner or augment(owner[event], seen):
                owner[event] = use
                return True
        return False

    for use in range(len(demands)):
        augment(use, set())
    unmatched = set(range(len(demands))) - set(owner.values())
    neighbors = set()
    for use in unmatched:
        assert not augment(use, neighbors)
    witness = unmatched | {owner[event] for event in neighbors}
    assert len(witness)-len(neighbors) == len(unmatched)
    return len(owner), witness, neighbors


def graph(row, tier_one=False):
    c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25,d = row
    distinct = (480 + 5*c + 3)//4 - 2*p
    demands = ['full']*max(0, distinct-32) + ['cheap']*max(0, distinct-4)
    if tier_one:
        supplies = ([{'full', 'cheap'}]*(n1+d) + [{'full'}]*(n0-n1+d)
                    + [{'cheap'}]*m4)
    else:
        supplies = [{'full', 'cheap'}]*(n0+2*d) + [{'cheap'}]*m4
    return demands, supplies


if __name__ == '__main__':
    rows = sorted(enumerate_rows(438, True))
    for tier_one in (False, True):
        deficits = []
        for row in rows:
            demands, supplies = graph(row, tier_one)
            size, witness, neighbors = match(demands, supplies)
            deficits.append(len(demands)-size)
        print('tier_one',tier_one,'deficits',deficits)
