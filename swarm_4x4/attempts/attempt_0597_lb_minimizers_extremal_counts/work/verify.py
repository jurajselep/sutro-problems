#!/usr/bin/env python3
"""Independently check the native projection, and replay selector exclusions exactly."""
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path
import importlib.util
import json
import sys

from census import ATTEMPTS, SWARM, WORK, native_rows

sys.dont_write_bytecode = True


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def native():
    sys.path.insert(0, str(SWARM/"scripts"))
    reference = load_module("benchmark_joint_reserve", SWARM/"scripts/benchmark_joint_reserve.py")
    reference_rows = reference.reference_rows(449, "small-product-visibility")
    projected = {r for r in reference_rows if r[11:13] == (20,10)}
    assert projected == set(native_rows())
    print("Independent CP-SAT and Rust agree on all",len(projected),"tight rows",flush=True)


def score(mask, weights):
    return sum(weight for i, weight in enumerate(weights) if mask >> i & 1)


def named_orbits(cuts, mask, h):
    stabilizer = [p for p in cuts.perms if cuts.translate(p,mask) == mask]
    bits = [i+1 for i in range(15) if mask>>i & 1]
    unseen = {cuts.mask(ss) for ss in combinations(bits,h)}
    while unseen:
        representative = min(unseen)
        orbit = {cuts.translate(p,representative) for p in stabilizer}
        unseen -= orbit
        yield representative,len(orbit)


def selector():
    archive = next(ATTEMPTS.glob("attempt_0590_*/work"))
    cuts = load_module("cuts", archive/"cuts.py")
    profiles = {tuple(row) for row in json.loads((archive/"frontier449.json").read_text())["profiles"]}
    ordinary = {tuple(row["profile"]): row for row in json.loads((archive/"cuts449.json").read_text())}
    signed = {tuple(row["profile"]): row for row in json.loads((archive/"separators449.json").read_text())}
    named = {tuple(row["profile"]): row for row in map(json.loads,(archive/"named449.jsonl").read_text().splitlines())}
    assert profiles == ordinary.keys() == signed.keys() == named.keys()
    checks = Counter()
    for pr in sorted(profiles):
        p,c,d,b,z,h,n = pr
        nonleaf = 2*p-d-b
        wide = min(b,nonleaf)
        populations = (d-nonleaf-z,nonleaf-wide,wide)
        assert min(populations) >= 0
        orbits = cuts.representatives(h+n)
        assert sum(mult for _,mult in orbits) == comb(15,h+n)
        surviving = {mask:mult for mask,mult in orbits if cuts.allowed_exception(pr,mask)}
        assert surviving == dict(ordinary[pr]["reps"])
        checks["ordinary_representatives"] += len(orbits)
        later = dict(signed[pr]["remaining"])
        cuts_by_mask = {mask:(mult,weights) for mask,mult,weights in signed[pr]["certificates"]}
        assert later.keys().isdisjoint(cuts_by_mask)
        assert surviving == later | {mask:mult for mask,(mult,_) in cuts_by_mask.items()}

        def upper(mask, weights):
            local = (cuts.allowed(mask,cuts.leaves),cuts.allowed(mask,cuts.pairs),cuts.branch)
            if populations[0] and not local[0]:
                return None
            return sum(count*max((score(v,weights) for v in choices),default=0)
                       for count,choices in zip(populations,local))

        for mask,(_,weights) in cuts_by_mask.items():
            extra = sorted(w for i,w in enumerate(weights) if mask>>i & 1)
            assert all(w>=0 for w in extra)
            low = 32*sum(weights)+sum(extra)+sum(extra[:h])
            bound = upper(mask,weights)
            assert bound is None or bound < low
            checks["signed_certificates"] += 1
        named_expected = {(mask,hi):mult*submult for mask,mult in later.items()
                          for hi,submult in named_orbits(cuts,mask,h)}
        kept = {(mask,hi):mult for mask,hi,mult in named[pr]["remaining"]}
        removed = {(mask,hi):mult for mask,hi,mult,_ in named[pr]["certificates"]}
        assert kept.keys().isdisjoint(removed)
        assert named_expected == kept | removed
        assert sum(named_expected.values()) == named[pr]["tested"]
        for mask,hi,_,weights in named[pr]["certificates"]:
            assert hi & mask == hi
            assert all(w>=0 for i,w in enumerate(weights) if hi>>i & 1)
            low = 32*sum(weights)+score(mask,weights)+score(hi,weights)
            bound = upper(mask,weights)
            assert bound is None or bound < low
            checks["named_certificates"] += 1
        checks["retained_named_assignments"] += sum(kept.values())
    print("Selector replay",dict(checks),flush=True)


if __name__ == "__main__":
    if "--selectors" in sys.argv:
        selector()
    if "--native" in sys.argv:
        native()
