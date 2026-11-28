from pathlib import Path
p=Path('work/joint.py')
s=p.read_text()
s=s.replace("    if args.pivot is not None:\n        anchor = pos[args.pivot]","""    if args.pivot is not None:
        anchor = pos[args.pivot]
        if args.cut_crossings is not None:
            crossing = []
            for i in range(left,suffix):
                if i == args.pivot:
                    continue
                moved = model.new_bool_var(f'crossed_cut{i}')
                crossed = pos[i] > anchor if i < args.pivot else pos[i] < anchor
                stayed = pos[i] < anchor if i < args.pivot else pos[i] > anchor
                model.add(crossed).only_enforce_if(moved)
                guards = [~moved]
                if i in optional:
                    model.add_implication(moved,optional[i])
                    guards.append(optional[i])
                model.add(stayed).only_enforce_if(guards)
                crossing.append(moved)
            model.add(sum(crossing) <= args.cut_crossings)""")
s=s.replace("    p.add_argument('--cut-owner',type=int)","    p.add_argument('--cut-owner',type=int)\n    p.add_argument('--cut-crossings',type=int)")
p.write_text(s)
