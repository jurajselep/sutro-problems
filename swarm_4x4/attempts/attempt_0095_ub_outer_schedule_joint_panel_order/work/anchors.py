"""Find distinct prior 665 multiplication/copy skeletons for tree-only retries."""
import argparse
from collections import defaultdict
from pathlib import Path
import random

from panel_search import W, ea, PanelSearch


def signature(program):
    rank = {i:i for i in range(32)}
    signature = []
    for op in program.ops:
        if op.code == 'add':
            continue
        rank[op.dest] = 32+len(signature)
        signature.append((op.code,tuple(sorted(rank[s] for s in op.srcs))))
    return tuple(signature)


if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--include',nargs='+',default=['0088','0079','0075','0071','0065','0062','0060'])
    p.add_argument('--score',type=int,default=665)
    args = p.parse_args()
    buckets = defaultdict(list)
    for i in args.include:
        for path in sorted(W.parents[1].glob(f'attempt_{i}*/work/*.ir')):
            try:
                raw = path.read_text()
                if ea.verify_and_score_ir(raw) != args.score:
                    continue
                anchor = PanelSearch(raw)
            except (ValueError,KeyError):
                continue
            sig = signature(anchor.base)
            buckets[sig].append((anchor.pressure(anchor.original),path))
    base = PanelSearch((W/'control.ir').read_text())
    buckets.pop(signature(base.base),None)
    rng = random.Random(95)
    for index,(sig,group) in enumerate(sorted(buckets.items(),key=lambda x:(-len(x[1]),min(x[1])))):
        best_p, path = min(group)
        if index >= 45:
            break
        (W/f'anchor_{index:02d}.ir').write_text(path.read_text())
        print(index,len(group),best_p,path)
    print('distinct',len(buckets))
