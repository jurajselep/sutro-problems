from pathlib import Path
p = Path('work/joint.py')
s=p.read_text().replace('import json\n','')
s=s.replace('    width = right-left\n','''    suffix = right
    # Extra captures use separate operation slots. The original suffix moves
    # in the SSA numbering only; its physical text stays unchanged.
    live_at_left = {a:v for v,a in enumerate(addresses[:len(initial)+left])}
    extra = [live_at_left[int(a)] for a in args.extra.split(',') if a]
    for source in extra:
        index = right + len(initial)
        addresses.insert(index, 1)
        ops.insert(right, ('copy', (source,)))
        base_cost.insert(right, 0)
        for i in range(right+1, len(ops)):
            op, ss = ops[i]
            ops[i] = op, tuple(v + (v >= index) for v in ss)
        outputs = [v + (v >= index) for v in outputs]
        right += 1
        n += 1
    width = right-left
''')
s=s.replace('    model.add_all_different(pos.values())\n', '''    optional = {
        i:model.new_bool_var(f'run{i}') for i in range(left,right)
        if i >= suffix or (args.drop and ops[i][0] == 'copy'
                           and max(users[first+i], default=i) < right)
    }
    slots = [
        model.new_optional_fixed_size_interval_var(p,1,optional[i],f'slot{i}')
        if i in optional else model.new_fixed_size_interval_var(p,1,f'slot{i}')
        for i,p in pos.items()
    ]
    model.add_no_overlap(slots)
    for i,b in optional.items():
        model.add_hint(b,int(i<suffix))
''')
s=s.replace("        if root in absorbed or ops[root-first][0] != 'add':","        if args.no_trees or root in absorbed or ops[root-first][0] != 'add':")
s=s.replace('            if len(alts) == 1:', '            if len(alts) == 1 and i not in optional and alts[0]-first not in optional:')
s=s.replace('                model.add_hint(flag,int(v==s))','''                model.add_hint(flag,int(v==s and i<suffix))
                if v-first in optional:
                    model.add_implication(flag,optional[v-first])''')
s=s.replace('model.add_hint(actual_read,i-left if v==s else 0)','model.add_hint(actual_read,i-left if v==s and i<suffix else 0)')
s=s.replace('            model.add_exactly_one(flags.values())','''            if i in optional:
                model.add(sum(flags.values()) == optional[i])
            else:
                model.add_exactly_one(flags.values())''')
s=s.replace('            if abs(t-tier(addr)) > args.tier_band:', '            if v-first < suffix and abs(t-tier(addr)) > args.tier_band:')
s=s.replace('model.add_hint(b,int(addr in pool))','model.add_hint(b,int(addr in pool and v-first<suffix))')
s=s.replace('        model.add_exactly_one(bs)','''        if v-first in optional:
            model.add(sum(bs) == optional[v-first])
        else:
            model.add_exactly_one(bs)''')
s=s.replace("read_cost = model.new_int_var(1,tier(max_addr),f'cost{i}_{j}')","""read_cost = model.new_int_var(0,tier(max_addr),f'cost{i}_{j}')
        if i in optional:
            model.add(read_cost == 0).only_enforce_if(~optional[i])
        else:
            model.add(read_cost >= 1)""")
s=s.replace('model.add_hint(read_cost,tier(addresses[ops[i][1][j]]))','model.add_hint(read_cost,tier(addresses[ops[i][1][j]]) if i<suffix else 0)')
s=s.replace('            for i in order:\n','            for i in order:\n                if i in optional and not self.value(optional[i]):\n                    continue\n')
s=s.replace('lines[right+1:]', 'lines[suffix+1:]')
s=s.replace('            if score < 665:\n                Path(\'candidate/best_4x4.ir\').write_text(text)\n                self.stop_search()','''            incumbent = Path('candidate/best_4x4.ir')
            if score < matmul.score_4x4(incumbent.read_text()):
                proposal = Path(args.output)
                incumbent.write_text(proposal.read_text())
                self.stop_search()''')
s=s.replace('random_seed = 105','random_seed = 210')
s=s.replace("    p.add_argument('--color-exit'",'''    p.add_argument('--extra',default='')
    p.add_argument('--drop',action='store_true')
    p.add_argument('--no-trees',action='store_true')
    p.add_argument('--color-exit\'''' )
p.write_text(s)
