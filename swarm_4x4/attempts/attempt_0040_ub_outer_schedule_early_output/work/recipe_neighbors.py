"""Vary the first and second tree retimings together along the successful recipe."""
from itertools import product
from early import BASE,W,ea,run
from cross import move_jobs

def jobs():
    final=ea.parse_ir_to_ssa((W/'combined_667_9-0-0.ir').read_text())[0]
    patterns=[]
    # The reference tail schedule is independent of both earlier tree layouts.
    tags=ea.decompile_semantics(final)
    reference=[(o.code,tags[o.dest]) for o in final.ops[-11:]]
    for c0,a0,b0,c10,d in product([2,8],[0],range(2,11),[9,10,11],[0,2]):
        pg=ea.rebuild_reduction_trees(BASE,{0:(c0,a0,b0,0),10:(c10,0,d,0)})
        sem=ea.decompile_semantics(pg)
        tail=[o for o in pg.ops if (o.code,sem[o.dest]) in reference]
        if len(tail)!=len(reference):
            continue
        by_tag={(o.code,sem[o.dest]):o for o in tail}
        prefix=[o for o in pg.ops if o not in tail]
        new=ea.SSAProgram(prefix+[by_tag[k] for k in reference],pg.outputs)
        if not ea.verify_classical_ssa(new):
            continue
        desc=dict(c0=(c0,a0,b0),c10=(c10,d))
        yield desc,new,667
        for change,trial,_ in move_jobs(new,667,4,[1,2]):
            if change['start']>=124 and change['target']>=124:
                yield dict(**desc,move=change),trial,667
if __name__=='__main__':
    run(jobs(),'recipe_neighbors',1)
