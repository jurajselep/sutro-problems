from pathlib import Path
p=Path('work/joint.py')
s=p.read_text()
s=s.replace("    if args.require_extra:\n", """    if args.max_extra is not None:
        model.add(sum(optional[i] for i in range(suffix,right)) <= args.max_extra)
    if args.require_extra:
""")
s=s.replace("    p.add_argument('--require-extra',action='store_true')","    p.add_argument('--require-extra',action='store_true')\n    p.add_argument('--max-extra',type=int)")
s=s.replace("and (v < first+left or v-first-left-args.band < i-left+args.band)]","and (v < first+left or v >= first+suffix or v-first-left-args.band < i-left+args.band)]")
p.write_text(s)
