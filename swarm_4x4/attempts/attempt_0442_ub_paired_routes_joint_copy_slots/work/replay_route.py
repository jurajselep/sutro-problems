"""Check the selected integral columns and emit the physical program."""
import argparse
from collections import Counter
import json
from pathlib import Path

import numpy as np

from search_scipy import Model, N, W, ea
from semantic_scout import Trace


def record(program_path):
    trace = Trace(program_path)
    physical = Model(program_path,Counter())
    seed = W/'selected_arithmetic.ir'
    seed.write_text(trace.emit(trace.order,trace.ops))
    slots = Counter()
    gap = 0
    for event in physical.events:
        if event is None:
            slots[gap] += 1
        else:
            gap += 1
    payload = {
        'slots': dict(slots),
        'routes': [physical.baseline[r,physical.birth[r]:physical.last[r]+1].tobytes().hex()
                   for r in range(N)],
    }
    (W/'selected_routes.json').write_text(json.dumps(payload,indent=2)+'\n')


def emit():
    payload = json.loads((W/'selected_routes.json').read_text())
    model = Model(W/'selected_arithmetic.ir',
                  Counter({int(k):v for k,v in payload['slots'].items()}))
    for root,encoded in enumerate(payload['routes']):
        route = bytes.fromhex(encoded)
        assert len(route)==int(model.last[root]-model.birth[root]+1)
        assert route[0].bit_count()==1 and max(mask.bit_count() for mask in route)<=3
        model.add(root,route)
    usage = model.matrix() @ np.ones(N,dtype=int)
    assert np.all(usage[:N]==1) and np.all(usage[N:]<=model.cap)
    result = model.emit(model.columns)
    assert ea.verify_and_score_ir(result)==sum(model.costs)==665
    return result


if __name__=='__main__':
    cli = argparse.ArgumentParser()
    cli.add_argument('target',type=Path)
    cli.add_argument('--record',action='store_true')
    options = cli.parse_args()
    if options.record:
        record(options.target)
        assert emit()==options.target.read_text()
    else:
        options.target.write_text(emit())
