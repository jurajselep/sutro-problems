#!/usr/bin/env python3
"""Generate a finite set of local countermodels using exact two-bit ranks."""
from itertools import product
from time import perf_counter
from potential import rank, features
from pathlib import Path
import sys

def abstract_rows():
    backgrounds = [(), (1,), (2,), (3,), (1,2)]
    source_choices = list(product(range(4), range(2), range(2)))
    # Source fields are projected quadratic value, high tier, persists in suffix.
    # A multiplication consumes linear operands, whose quadratic projection is zero.
    def state(lo, hi):
        return len(hi), rank(hi), rank(lo + hi), rank(lo)
    for low, high, dsthigh, useful, op in product(backgrounds, backgrounds, range(2),
                                                   range(2), ('add','copy','mul')):
        for s in product(source_choices, repeat=(1 if op == 'copy' else 2)):
            if op == 'mul' and any(val for val,_,_ in s):
                continue
            dst = [s[0][0]] if op == 'copy' else (
                [s[0][0] ^ s[1][0]] if op == 'add' else range(4))
            remain = [list(low), list(high)]
            new = [[], []]
            for x,h,kept in s:
                (remain if kept else new)[h].append(x)
            before = state(remain[0]+new[0], remain[1]+new[1])
            for x in dst:
                after = [row.copy() for row in remain]
                if useful:
                    after[dsthigh].append(x)
                delta = tuple(b-a for b,a in zip(before,state(*after)))
                highbirth = useful*dsthigh
                yield delta + (highbirth*(op=='mul'), highbirth*(op!='mul')), sum(h for _,h,_ in s), (
                    low, high, dsthigh, useful, op, s, x)
    for low, high in product(backgrounds, repeat=2):
        yield state(list(low),list(high)) + (0,0), len(high), ('exit',low,high)

def screen(rows, options):
    winners=[]
    for w in options:
        if all(sum(a*b for a,b in zip(row,w)) <= cap for (row,cap) in rows):
            winners.append(w)
    return winners

def vectors(radius):
    return [(a,b,c,d,e,f) for a,e,f in product(range(radius+1),repeat=3)
            for b,c,d in product(range(-radius,radius+1),repeat=3)
            if any((a,b,c,d,e,f)) and not all(0 <= x <= 2 for x in (a,b,c,d,e,f))]

if __name__ == '__main__':
    start = perf_counter()
    rr = {}
    sample_count = 0
    for row, cap, witness in abstract_rows():
        rr.setdefault((row,cap),witness)
        sample_count += 1
    print('abstract setup', perf_counter()-start, 'generated',sample_count,'distinct',len(rr),
          'repeated',sample_count-len(rr))
    ir = {}
    for name in sys.argv[1:] or ['candidate/best_4x4.ir']:
        path = Path(name)
        for tier in (1,4,9,16,25):
            for row, cap, op in features(path,tier):
                ir.setdefault((row,cap), (name,tier,op))
    for name, options in [
        ('nonnegative', [w for w in product(range(3),repeat=6) if any(w)]),
        ('signed-only', vectors(2)),
        ('radius-3-shell', sorted(set(vectors(3)) - set(vectors(2))))]:
        start = perf_counter()
        actual = screen(ir, options)
        winners = screen(rr, actual)
        elapsed = perf_counter()-start
        print(name, len(options), len(actual), len(winners), f'{elapsed:.6f}s',
              round(len(options)/elapsed), 'unique vectors/s', flush=True)
        print(winners)
        for w in actual:
            if w not in winners and (name != 'radius-3-shell'):
                wtn = next((rr[row,cap],row,cap) for row,cap in rr if
                            sum(a*b for a,b in zip(row,w)) > cap)
                print('refuted',w,wtn)
