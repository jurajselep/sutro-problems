"""Construct the physical dependence DAG for register-window search on alternative schedules."""
from explore import _parse,w
import json
path=w.parent/'candidate/best_4x4.ir';ins,ops,outs=_parse(path.read_text())
with (w/'trace.txt').open('w') as f:
    print(len(ops),max(ins+outs+[a for _,args in ops for a in args]),file=f)
    for op,args in ops:
        if op!='copy' and len(args)==2:args=[args[0],args[0],args[1]]
        print(*args,*([] if len(args)==3 else [0]),file=f)
    print(*outs,file=f)
