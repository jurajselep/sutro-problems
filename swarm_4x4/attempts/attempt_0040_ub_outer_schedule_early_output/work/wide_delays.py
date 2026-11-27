"""Retiming around explicit copy and output cuts, including late reductions."""
from itertools import product
from random import Random
from early import ea,W,run

def jobs():
    pg=ea.parse_ir_to_ssa((W/'combined_667_9-0-0.ir').read_text())[0]
    targets=[0,4,8,10,12,6]
    trials=list(product(targets,range(15),[(0,10),(0,14),(0,20),(0,36),(4,10),(8,0),(10,0),(14,0),(20,0),(10,10),(16,16),(0,1),(0,3),(0,5),(1,2),(2,3)]))
    Random(404).shuffle(trials)
    for c,t,(a,b) in trials:
        choice={c:(t,a,b,0)}
        yield dict(trees=choice),ea.rebuild_reduction_trees(pg,choice),667
if __name__=='__main__':
    run(jobs(),'wide_delays',1)
