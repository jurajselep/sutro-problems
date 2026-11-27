"""Reschedule final-k column panels and the order of output tails within them."""
import argparse
from itertools import permutations
from early import BASE, SEM, W, ea, run

START = 83
PREFIX = BASE.ops[:START]
SUFFIX = BASE.ops[START:]
BUNDLES = {c:[op for op in SUFFIX if SEM[op.dest][:2] == ('C',c)] for c in range(16)}
PRODUCERS = {op.dest:op for op in SUFFIX}
SEED_ROWS = tuple(tuple(SEM[op.dest][1]//4 for op in SUFFIX if op.code=='mul' and SEM[op.dest][1]%4 == col) for col in range(4))
SEED_COLS = (3,2,1,0)

def build(cols, rows):
    done = set(range(32)) | {op.dest for op in PREFIX}
    ops = list(PREFIX)
    def append(op):
        for src in op.srcs:
            if src not in done:
                append(PRODUCERS[src])
        if op.dest not in done:
            done.add(op.dest)
            ops.append(op)
    for col in cols:
        for row in rows[col]:
            for op in BUNDLES[4*row+col]:
                append(op)
    return ea.SSAProgram(ops, BASE.outputs)

def variants(mode, cols, rows, cutoff):
    p = list(permutations(range(4)))
    options = set()
    if mode == 'single':
        options.update((col_order,rows) for col_order in p)
        for col in range(4):
            options.update((cols,rows[:col]+(row_order,)+rows[col+1:]) for row_order in p)
    elif mode == 'column-row':
        for col in range(4):
            for col_order in p:
                options.update((col_order,rows[:col]+(row_order,)+rows[col+1:]) for row_order in p)
    elif mode == 'row-pair':
        for i in range(4):
            for j in range(i+1,4):
                for a in p:
                    for b in p:
                        orders = list(rows)
                        orders[i],orders[j] = a,b
                        options.add((cols,tuple(orders)))
    for col_order, row_orders in sorted(options):
        yield dict(cols=col_order,rows=row_orders), build(col_order,row_orders), cutoff

if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--workers', type=int, default=4)
    p.add_argument('--mode',default='single',choices=['single','column-row','row-pair'])
    p.add_argument('--base')
    p.add_argument('--cutoff', type=int, default=671)
    p.add_argument('--label', default='panels')
    args = p.parse_args()
    cols,rows = SEED_COLS,SEED_ROWS
    if args.base:
        import json
        old = json.loads((W/args.base).read_text())['desc']
        cols,rows = tuple(old['cols']),tuple(map(tuple,old['rows']))
    run(variants(args.mode,cols,rows,args.cutoff),args.label,args.workers)
