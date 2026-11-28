"""Check concrete two-cut witnesses against their parent's permitted slots."""
import json
from pathlib import Path
import sys

from audit import records
from seam_batch import select
from seam import addr_cost, parse_ir_to_ssa
from score import score_4x4


def main():
    parent_file, *cases = map(Path,sys.argv[1:])
    parents = {i:ir for i,_,ir in records(parent_file)}
    total = 0
    for case in cases:
        children = {i:ir for i,_,ir in records(case.with_suffix(".irs"))}
        jobs = {}
        for line in case.with_suffix(".log").read_text().splitlines():
            if not line or not line[0].isdigit():
                continue
            source,serial,data = line.split(" ",2)
            jobs[int(serial)] = int(source),json.JSONDecoder().raw_decode(data)[0]
        for line in case.with_suffix(".edges").read_text().splitlines():
            source,child,serial = map(int,line.split())
            ident, cfg = jobs[serial]
            assert ident == source
            before, old_tags, _, _ = select(parents[source])
            after, new_addrs = parse_ir_to_ssa(children[child])
            _, new_tags, _, _ = select(children[child])
            assert len(before.ops) == len(after.ops)
            mobile = set(cfg["mobile"])
            windows = [range(a,b) for a,b in cfg["window"]]
            all_slots = {i for w in windows for i in w}
            # Match parent events to child events. Repeated equal-tag capture
            # writes may have more than one valid bijection.
            choices = []
            for i,old in enumerate(before.ops):
                allowable = all_slots if i in mobile else next((w for w in windows if i in w),(i,))
                opts = [j for j in allowable if after.ops[j].code == old.code
                        and new_tags[after.ops[j].dest] == old_tags[old.dest]]
                assert opts, (case,source,child,i)
                choices.append(opts)
            order = sorted(range(len(choices)),key=lambda i:len(choices[i]))
            matched = {}
            def place(k, used):
                if k == len(order):
                    return True
                i = order[k]
                for j in choices[i]:
                    if j in used:
                        continue
                    matched[i] = j
                    if place(k+1,used|{j}):
                        return True
                return False
            assert place(0,set())
            first,second = cfg["invert"]
            assert matched[first] > matched[second]
            _, old_addrs = parse_ir_to_ssa(parents[source])
            radii = [abs(addr_cost(old_addrs[32+i])-addr_cost(new_addrs[32+j]))
                     for i,j in matched.items()]
            radii.extend(abs(addr_cost(old_addrs[i])-addr_cost(new_addrs[i])) for i in range(32))
            assert max(radii) <= cfg["tier_radius"]
            if cfg["tier_budget"] is not None:
                assert sum(r > 0 for r in radii) <= cfg["tier_budget"]
            assert score_4x4(children[child]) == 665
            total += 1
        print(case,len(children),"replayed")
    print("DONE",total)


if __name__ == "__main__":
    main()
