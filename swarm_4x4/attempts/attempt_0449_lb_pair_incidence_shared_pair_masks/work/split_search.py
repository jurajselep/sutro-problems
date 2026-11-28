"""Seed 449: split six bivalent vertices and merge two pairs on a rank-32 control."""
from pathlib import Path
import json
from random import Random

from rank_controls import ATTEMPTS, F, WORK, audit, image

path = next(ATTEMPTS.glob("attempt_0405_*/work/witt_results.json"))
rng = Random(449)
items = [row for row in json.loads(path.read_text()) if row["directions"]==40]
for row in items:
    base = row["edges"]
    for attempt in range(40000):
        picks = rng.sample(range(40), 10)
        split = dict(zip(picks[:6], range(40,46)))
        a,b,c,d = picks[6:]
        merge = {b:a, d:c}
        keep = {u:i for i,u in enumerate(sorted(set(range(46))-merge.keys()))}
        incidence = split.copy()
        edges = []
        for u,v,t in base:
            pu,pv = (incidence.pop(u,u),incidence.pop(v,v))
            edges.append((keep[merge.get(pu,pu)],keep[merge.get(pv,pv)],t))
        if any(u==v for u,v,t in edges):
            continue
        if all(len(image(edges,f,44))>=32 for f in F):
            witness=audit(edges,f"seed 449 split/merge of {row['name']}")
            assert (witness["products"],witness["directions"],witness["frequent"])==(40,44,2)
            assert witness["violated_common_image_triples"]
            out=WORK/"counterexamples.json"
            controls=json.loads(out.read_text())
            controls=[c for c in controls if c["name"]!=witness["name"]]
            out.write_text(json.dumps(controls+[witness],indent=2)+"\n")
            print("witness on trial", attempt+1, witness["ranks"], "violations",
                  len(witness["violated_common_image_triples"]),flush=True)
            raise SystemExit(0)
    print("no witness from",row["name"],flush=True)
