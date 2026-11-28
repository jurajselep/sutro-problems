from pathlib import Path
import sys

def scan(path, cap=25):
    lines = Path(path).read_text().strip().splitlines()
    inputs = list(map(int, lines[0].split(',')))
    outputs = list(map(int, lines[-1].split(',')))
    ops = [(op, list(map(int, xs.split(',')))) for op, xs in (line.split() for line in lines[1:-1])]
    live = dict(zip(outputs, [len(ops)+1]*len(outputs)))
    last = {}
    for t, (op, (dst, *src)) in reversed(list(enumerate(ops, 1))):
        if dst in live:
            last[t, dst] = live.pop(dst)
            for a in src:
                live.setdefault(a,t)
    last.update({(0,a):t for a,t in live.items()})
    cells = {a: (0, 1 << i) for i,a in enumerate(inputs)}
    carriers = {}
    # Track original read ancestry through copies and arithmetic.
    labels = {a: 1<<i for i,a in enumerate(inputs)}
    lost = {}
    first = None
    for t, (op,(dst,*src)) in enumerate(ops,1):
        old, lin = cells.get(dst,(0,0))
        flags = 0
        if (t,dst) in last:
            for a in src:
                flags |= labels.get(a,0)
        if flags:
            for i in range(32):
                if flags >> i & 1:
                    carriers[i] = t
        if old==0 and dst in inputs and dst<=cap and last.get((old,dst),0)<=t:
            i=inputs.index(dst)
            if i not in lost:
                lost[i]=t,dst
        new = 0
        if op != 'mul':
            for a in src:
                new ^= cells.get(a,(0,0))[1]
        cells[dst]=t,new
        labels[dst]=flags
    high = [t for t,(_,(_, *src)) in enumerate(ops,1) for a in src if a>cap]
    for i,(t,dst) in sorted(lost.items(),key=lambda p:p[1]):
        if (end:=carriers.get(i,0))>t:
            first=(t,dst,last.get((0,dst)),end,sum(t<r<=end for r in high))
            break
    print(path, 'first input displacement with downstream structural ancestry', first, 'total high', len(high)+sum(a>cap for a in outputs))
if __name__ == '__main__':
    for path in sys.argv[1:]:
        scan(path)
