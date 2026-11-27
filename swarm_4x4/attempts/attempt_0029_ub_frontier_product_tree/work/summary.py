"""Summarize completed trials. Scores in cost_* include pruned lower bounds."""
from collections import Counter, defaultdict
import json

from frontier import W

for name in ('scan','full','swap','shared_swap','beam','retime',
             'joint','joint_full','targeted','window','joint_pair'):
    tally=defaultdict(Counter)
    witnesses=defaultdict(list)
    bounds=defaultdict(list)
    controls=[]
    for line in (W/(name+'.jsonl')).read_text().splitlines():
        try:
            r=json.loads(line)
        except json.JSONDecodeError:
            continue
        if 'control' in r:
            controls.append(r)
            continue
        if 'counts' in r:
            seed=r['seed']
            tally[seed]['jobs']+=r.get('jobs',1)
            tally[seed].update({k:v for k,v in r['counts'].items() if not k.startswith('cost_')})
            witnesses[seed].extend(tuple(x) for x in r['verified'])
        else:
            seed=r['path'].split('_')[0].split('.')[0]
            variant='control' if r['path']==seed+'.ir' else r.get('status',r.get('result','mip'))
            tally[seed][variant]+=1
            if r.get('lb') is not None:
                bounds[seed].append(r['lb'])
            if 'verified_score' in r:
                witnesses[seed].append((r['verified_score'],r['output']))
    print(name)
    for control in controls:
        print('  ',control)
    for seed in ('incumbent','outer'):
        print('  ',seed,dict(tally[seed]),
              'best',sorted(witnesses[seed])[:2],
              'bound_range',(min(bounds[seed]),max(bounds[seed])) if bounds[seed] else None)
