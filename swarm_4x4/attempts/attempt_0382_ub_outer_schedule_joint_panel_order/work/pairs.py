"""Certify mandatory-clique lower bounds for pair splits of the expanded middle."""
import argparse
import itertools
from types import SimpleNamespace

from graph_path import Window, ea, cliques, windows_graph, maximize_cliques, price, WORK, enumerate_graph


def run(args):
    pg,_ = ea.parse_ir_to_ssa((WORK/'control.ir').read_text())
    n,b,e,reads,_,_ = ea.extract_liveness_and_cliques(pg)
    trace = SimpleNamespace(n=n, birth=b, end=e, reads=reads, pg=pg, m=len(pg.ops))
    left,right = map(int, args.window.split(':'))
    win = Window(pg, left, right)
    anchor = [tuple(map(int,x.split(':'))) for x in args.before]
    if args.depth:
        layers = enumerate_graph(win, 40000, 0, {}, [(i-left,j-left) for i,j in anchor])
        cases = list(layers[args.depth])
        options = [([(left+i,left+j) for i in range(right-left) if done>>i&1
                     for j in range(right-left) if not(done>>j&1)], done)
                   for done,_ in cases]
    else:
        pairs = args.pairs or list(f'{i}:{j}' for i,j in itertools.combinations(range(left,right),2))
        options = [([edge], edge) for x in pairs
                   for pair in [tuple(map(int,x.split(':')))] for edge in [pair,pair[::-1]]]
    for edges,key in options:
        graph = windows_graph(trace,left,right,anchor+edges)
        if graph is None:
            print(key,'CYCLE',flush=True)
            continue
        rows=maximize_cliques([*win.outside,*cliques(graph)])
        floor,_,_=price(reads,{row:list(range(1,2*args.tiers,2)) for row in rows})
        print(key, floor/1024, len(rows),flush=True)


if __name__ == '__main__':
    p=argparse.ArgumentParser()
    p.add_argument('window')
    p.add_argument('--tiers',type=int,default=23)
    p.add_argument('--depth',type=int)
    p.add_argument('--before',action='append',default=[])
    p.add_argument('pairs',nargs='*')
    run(p.parse_args())
