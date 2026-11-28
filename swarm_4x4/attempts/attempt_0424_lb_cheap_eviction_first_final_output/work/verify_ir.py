"""Check each interval against exact mod-2 polynomial values in a valid IR."""
from itertools import combinations, product
from pathlib import Path
from probe import ROOT, THRESHOLDS, demand

def verify(file):
    rows = file.read_text().splitlines()
    inputs = tuple(map(int, rows[0].split(',')))
    exits = tuple(map(int, rows[-1].split(',')))
    mem = {addr: ({1 << i}, -1) for i,addr in enumerate(inputs)}
    reads = []
    for pc, row in enumerate(rows[1:-1]):
        op, args = row.split()
        dst,*ports = map(int,args.split(','))
        reads.append([(a,b,p) for a in ports for p,b in [mem[a]]])
        args = [p for _,_,p in reads[-1]]
        if op == 'mul':
            poly = set()
            for x,y in product(*args):
                assert not x&y
                poly.symmetric_difference_update({x|y})
        elif op == 'copy':
            poly = args[0]
        else:
            assert op in ('add','sub')
            poly = args[0] ^ args[1]
        mem[dst] = poly,pc
    for i,a in enumerate(exits):
        row,col = divmod(i,4)
        assert mem[a][0] == {(1<<(4*row+k)) | (1<<(16+4*k+col)) for k in range(4)}
    final = [mem[a][1] for a in exits]
    cuts = sorted(pc+1 for pc in final)
    for tier in THRESHOLDS:
        checks = 0
        max_demand = 0
        for a,b in combinations(cuts,2):
            high,need = 0,0
            for lo,hi in [(0,a),(a,b),(b,len(reads))]:
                entry = {addr: p for row in reads[lo:hi] for addr,pc,p in row if pc<lo}
                hasq = lambda p: any(m.bit_count()==2 for m in p)
                hasl = lambda p: any(m.bit_count()==1 for m in p)
                quadratics = sum(hasq(p) for p in entry.values())
                free = sum(hasl(p) and (addr<=tier or hasq(p)) for addr,p in entry.items())
                target = sum(1<<j for j,pc in enumerate(final) if lo<=pc<hi)
                local_high = sum(addr>tier and not hasq(p)
                                 for row in reads[lo:hi] for addr,_,p in row)
                local_need = max(0,demand(target,quadratics,True)-free)
                assert local_need <= local_high, (tier,lo,hi,local_need,local_high)
                high += local_high
                need += local_need
            max_demand = max(max_demand,need)
            checks += 1
        print(file.name, 'threshold',tier,'pairs',checks,'highest demand',max_demand,'actual',high)

if __name__ == '__main__':
    verify(ROOT/'candidate/best_4x4.ir')
