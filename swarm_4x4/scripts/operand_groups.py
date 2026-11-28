"""Group read-count tuples by the physical endpoint counts their tier budgets admit."""
from collections import Counter


def strict_groups(rows, frequent_surplus=False, small_product_visibility=False):
    """Bound the distinct endpoint count D from simultaneous plain covers."""
    groups = Counter()
    for c, n0, n1, _, m4, _, _, p, _, _, r9, _, _, d in rows:
        floor = max(120+c+(c+3)//4, 121 if p < 40 else 120)
        if frequent_surplus and (4*p < 152+3*c+(c+3)//4 or (small_product_visibility and p <= 38)):
            floor = max(floor, (488+5*c)//4)
        budgets = (4+m4, r9+c-22)
        upper = min(min((n0+b+32+2*d)//2, b+n1+d) for b in budgets)
        if frequent_surplus:
            groups[c, p, floor-2*p, upper] += 1
        else:
            groups[p, floor-2*p, upper] += 1
    if frequent_surplus:
        return [dict(frequent=c, products=p, distinct_min=low, distinct_max=high, rows=n)
                for (c, p, low, high), n in sorted(groups.items())]
    return [dict(products=p, distinct_min=low, distinct_max=high, rows=n)
            for (p, low, high), n in sorted(groups.items())]
