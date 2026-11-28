from pathlib import Path
p=Path('work/joint.py')
s=p.read_text()
s=s.replace("""    pos = {i:model.new_int_var(max(0, i-left-args.band), min(width-1, i-left+args.band),
                              f'p{i}') for i in range(left, right)}""","""    pos = {
        i:model.new_int_var(0 if i >= suffix else max(0,i-left-args.band),
                            width-1 if i >= suffix else min(width-1,i-left+args.band),
                            f'p{i}')
        for i in range(left,right)
    }
    for edge in args.before:
        a,b = map(int,edge.split(','))
        model.add(pos[a] < pos[b])
""")
s=s.replace("    for pool, intervals in zip(groups,buckets):", """    if args.pivot is not None:
        anchor = pos[args.pivot]
        occupancy = defaultdict(list)
        for v in starts:
            born = model.new_bool_var(f'born_at_cut{v}')
            needed = model.new_bool_var(f'needed_at_cut{v}')
            model.add(starts[v] < anchor).only_enforce_if(born)
            model.add(starts[v] >= anchor).only_enforce_if(~born)
            model.add(ends[v] >= anchor).only_enforce_if(needed)
            model.add(ends[v] < anchor).only_enforce_if(~needed)
            for g,pool in enumerate(groups):
                t = tier(pool[0])
                if t > 3:
                    continue
                if v in fixed and fixed[v] in pool:
                    flags = [born,needed]
                elif (v,g) in chosen:
                    flags = [born,needed,chosen[v,g]]
                else:
                    continue
                on_cut = model.new_bool_var(f'cut{v}_{g}')
                model.add_bool_and(flags).only_enforce_if(on_cut)
                model.add_bool_or([~b for b in flags]).only_enforce_if(~on_cut)
                occupancy[g].append(on_cut)
                if t == 1 and args.cut_owner == v-first:
                    model.add(on_cut == 1)
        for g, flags in occupancy.items():
            model.add(sum(flags) <= len(groups[g]))
    for pool, intervals in zip(groups,buckets):""")
s=s.replace("    p.add_argument('--promotions',type=int)","""    p.add_argument('--promotions',type=int)
    p.add_argument('--pivot',type=int)
    p.add_argument('--cut-owner',type=int)
    p.add_argument('--before',action='append',default=[])""")
p.write_text(s)
