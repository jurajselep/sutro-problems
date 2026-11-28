"""Independently verify all coverage claims using local equation witnesses."""
import json
from itertools import combinations
from dual import WORK, ATTEMPTS, forms, replay, verify_solution

graphs={g["id"]:g for g in json.loads(next(ATTEMPTS.glob("attempt_0528_*/work/certificates.json")).read_text())}
for r in json.loads((WORK/"exceptions.json").read_text()):
    g=graphs[r["id"]]
    for mask,conflict in r["conflicts"].items():
        component=conflict["members"]
        inside=[]
        for i,j,t in g["edges"]:
            assert (i in component)==(j in component)
            if i in component: inside.append((component.index(i),component.index(j),t))
        cert=conflict["certificate"]
        assert int(mask)==sum(1<<s for s in {s for s,_,_ in cert})
        replay(len(component),inside,conflict)
    masks=[int(m) for m in r["conflicts"]]
    checked=0
    # Iterate over missing selectors in binary-counter order, independently of search.
    for missing in range(1<<15):
        if missing.bit_count()<r["minimum"]:
            assert any((m & (missing<<1))==0 for m in masks)
            checked+=1
    selectors=[s for s in range(1,16) if s not in r["exceptions"]]
    assert len(selectors)+r["minimum"]==15
    n=len(g["columns"])
    verify_solution(n,forms(n,g["edges"]),selectors,{"solution":r["extension"]})
    print(r["id"],"verified",len(masks),"local equations certificates,",checked,"covered exception sets")
