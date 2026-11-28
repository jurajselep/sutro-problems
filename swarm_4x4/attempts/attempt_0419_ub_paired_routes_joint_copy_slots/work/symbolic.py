"""Independent sparse integer polynomial replay for the selected program."""
from collections import Counter
from pathlib import Path
import sys


def main(path):
    header,*body,footer=Path(path).read_text().splitlines()
    addresses=list(map(int,header.split(',')))
    memory={addr:Counter({(i,):1}) for i,addr in enumerate(addresses)}
    for line in body:
        code,operands=line.split()
        dst,*src=map(int,operands.split(','))
        if code=='copy':
            result=memory[src[0]].copy()
        else:
            left,right=(memory[s] for s in ([dst,*src] if len(src)==1 else src))
            if code=='mul':
                result=Counter()
                for x,xv in left.items():
                    for y,yv in right.items():
                        key=tuple(sorted(x+y))
                        assert len(key)<=2
                        result[key]+=xv*yv
            else:
                assert code in ('add','sub')
                result=left.copy()
                for key,value in right.items():
                    result[key]+=value if code=='add' else -value
        memory[dst]=Counter({key:value for key,value in result.items() if value})
    for n,addr in enumerate(map(int,footer.split(','))):
        i,j=divmod(n,4)
        expected=Counter({(4*i+k,16+4*k+j):1 for k in range(4)})
        assert memory[addr]==expected
    print('Independent symbolic replay matched all 16 outputs.')


if __name__=='__main__':
    main(sys.argv[1])
