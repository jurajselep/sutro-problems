from pathlib import Path
p=Path('work/joint.py')
s=p.read_text()
a=s.index('    extra = [live_at_left')
b=s.index('    width = right-left',a)
s=s[:a]+'''    extra = [(live_at_left[int(a)],1,None) for a in args.extra.split(',') if a]
    if args.handoff is not None:
        op = args.handoff
        assert left <= op < right and ops[op][0] == 'copy'
        original = len(initial)+op
        extra.append((ops[op][1][0],addresses[original],original))
    handoffs = set()
    for source, address, handoff in extra:
        index = right + len(initial)
        addresses.insert(index, address)
        ops.insert(right, ('copy', (source,)))
        base_cost.insert(right, 0)
        def shift(v):
            return index if v == handoff else v + (v >= index)
        for i in range(right+1, len(ops)):
            op, ss = ops[i]
            ops[i] = op, tuple(shift(v) for v in ss)
        outputs = [shift(v) for v in outputs]
        if handoff is not None:
            handoffs.add(right)
        right += 1
        n += 1
'''+s[b:]
s=s.replace("        if i >= suffix or (args.drop and ops[i][0] == 'copy'\n                           and max(users[first+i], default=i) < right)","""        if i not in handoffs and (i >= suffix or (args.drop and ops[i][0] == 'copy'
                           and max(users[first+i], default=i) < right))""")
s=s.replace("sum(optional[i] for i in range(suffix,right))","sum(optional[i] for i in range(suffix,right) if i in optional)")
s=s.replace("            if s not in alts:\n", "            if i in handoffs:\n                alts = [first+args.handoff]\n                s = alts[0]\n            if s not in alts:\n")
s=s.replace("        model.add_hint(p,i-left)","        if i not in handoffs:\n            model.add_hint(p,i-left)")
s=s.replace("    p.add_argument('--max-extra',type=int)","    p.add_argument('--max-extra',type=int)\n    p.add_argument('--handoff',type=int)")
p.write_text(s)
