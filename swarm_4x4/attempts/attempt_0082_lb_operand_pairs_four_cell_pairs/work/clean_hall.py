"""Match four-cell operand roles and clean-basis roles to disjoint event slots."""
from collections import Counter
from hall_probe import match
from rows import enumerate_rows


def evaluate(row):
    c,n0,n1,n4,m4,q4,t0,p,q1,e4,r9,r16,r25,d = row
    supplies = [{'arrival', 'touch'}]*(2*n0) + [{'arrival'}]*(2*(m4+d))
    best = None
    for clean in range(33):
        distinct = (480+5*max(c,clean)+3)//4-2*p
        demands = ['arrival']*(2*max(0,distinct-4)) + ['touch']*(32-clean)
        size, witness, neighbors = match(demands, supplies)
        result = len(demands)-size, clean, Counter(demands[i] for i in witness), len(neighbors)
        if best is None or result[:2] < best[:2]:
            best = result
        if not result[0]:
            break
        if c == 0 and clean == 0 and len(demands) - len(supplies) == result[0] and distinct >= 4:
            # The whole demand set is already a maximum Hall witness.
            # Each increment of clean adds at least two arrival vertices
            # and removes exactly one touch vertex, so its deficit only grows.
            break
    return best


if __name__ == '__main__':
    for cap in (438, 439):
        rows = sorted(enumerate_rows(cap, True))
        deficits = []
        for row in rows:
            gap, clean, witness, neighbors = evaluate(row)
            deficits.append(gap)
            if cap == 438:
                print(row, 'minimum deficit', gap, 'clean', clean,
                      'witness', dict(witness), 'neighbors', neighbors)
        print(cap, 'survivors', deficits.count(0), 'minimum deficit histogram', dict(sorted(Counter(deficits).items())))
