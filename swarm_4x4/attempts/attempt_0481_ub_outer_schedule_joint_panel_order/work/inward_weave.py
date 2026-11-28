"""Joint late production and early consumption through one connected DAG region."""
from itertools import combinations
import sys

from seam import identity, deps, ops, targets, splice, scan, valid

def templates(a,b):
    other, = deps[b]-{a}
    stem = {a,b,other}
    yield stem
    for p in deps[other]:
        if ops[p].code == 'copy' or ops[p].code == 'mul':
            yield stem | {p}
            if ops[p].code == 'mul':
                for stage in deps[p]:
                    if ops[stage].code == 'copy':
                        yield stem | {p,stage}
    if ops[other].code == 'add':
        yield stem | {p for p in deps[other] if ops[p].code == 'mul'}
    if ops[other].code == 'mul':
        stages = {p for p in deps[other] if ops[p].code == 'copy'}
        if len(stages) == 2:
            yield stem | stages

def extensions(region):
    if not region:
        yield ()
    for i in sorted(region):
        if not deps[i] & region:
            for tail in extensions(region-{i}):
                yield (i,) + tail

def all_compact():
    for a,b in targets:
        anchor, = deps[b]-{a}
        for region in templates(a,b):
            for order in extensions(region):
                for width in (len(region),len(region)+1,len(region)+2):
                    for start in range(max(a+1,anchor-width-2),min(b-width+2,anchor+5)):
                        for other_slots in combinations(range(start,start+width-1), len(region)-1):
                            slots = (*other_slots,start+width-1)
                            trace = splice(identity,order,slots)
                            where = {i:j for j,i in enumerate(trace)}
                            if where[a] <= a or where[b] >= b:
                                continue
                            if (where[b]-where[a]) > (b-a)//2:
                                continue
                            yield trace,order,(a,b),where[a]

def tile():
    for a,b in targets:
        sibling, = deps[b]-{a}
        stages = {i for i in deps[sibling] if ops[i].code == 'copy'}
        for stage in sorted(stages):
            for neighbor in sorted(i for i in range(stage+1,min(len(ops),b+1))
                                   if i != sibling and stage in deps[i] and ops[i].code == 'mul'):
                end = sorted(j for j in range(neighbor+1,min(len(ops),b+2))
                             if neighbor in deps[j] and ops[j].code == 'add')
                for follower in [(),tuple(end)]:
                    region = {stage,sibling,b,neighbor,*follower}
                    for order in extensions(region):
                        for width in (len(region),len(region)+2,len(region)+4):
                            for start in range(max(a+1,stage-2),min(b-width+2,stage+4)):
                                for inner in combinations(range(start+1,start+width-1), len(region)-2):
                                    slots = (start,*inner,start+width-1)
                                    if slots[order.index(b)] >= b:
                                        continue
                                    yield splice(identity,order,slots),order,(a,b),stage+1

if __name__ == '__main__':
    mode = sys.argv[1]
    scan(mode, {'inward':all_compact,'tile':tile}[mode](), .22)
