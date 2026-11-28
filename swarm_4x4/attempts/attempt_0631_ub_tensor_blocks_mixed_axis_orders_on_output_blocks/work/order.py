from pathlib import Path
import itertools
work=Path(__file__).resolve().parent
control=(work.parent/'candidate/best_4x4.ir').read_text().splitlines()
labels={int(a):i for i,a in enumerate(control[0].split(','))}
order=[]
for line in control[1:-1]:
    op,rest=line.split()
    d,*args=map(int,rest.split(','))
    if len(args)==1 and op!='copy': args.insert(0,d)
    if op=='copy': labels[d]=labels[args[0]]
    else:
        if op=='mul':
            x,y=sorted(labels[a] for a in args)
            i,k=divmod(x,4); kk,j=divmod(y-16,4); assert k==kk
            order.append((i,k,j))
        labels[d]=100
assert set(order)==set(itertools.product(range(4),repeat=3))
(work/'order.txt').write_text('\n'.join(' '.join(map(str,r)) for r in order)+'\n')
