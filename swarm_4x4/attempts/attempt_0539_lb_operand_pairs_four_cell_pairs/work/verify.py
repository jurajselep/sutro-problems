"""Independent integer replay of three price vectors and two physical witnesses.

The certificate replay never calls a solver. It batches each possible source map
across the entire placement triangle and recomputes group minima from prices.
"""
from itertools import product
import json
import numpy as np
from retiming import ROOT, N, T, SCALE, birth, end, reads, demands, TARGET

def replay_prices():
    pairs = np.array([(i,j) for i in range(N) for j in range(i,N)])
    first,second = pairs.T
    time = np.vstack([3*first,3*second+(first==second),
                      *(np.full(len(first),t) for t,_,_ in demands)])
    starts = np.vstack([np.zeros(len(first),dtype=int),time[:2]+1])
    caps = 2*np.arange(1,T+1)-1
    infinity = 10**12
    bounds = np.full((2,len(first)), -infinity, dtype=np.int64)
    for prices in map(json.loads,(ROOT/'certificate.jsonl').read_text().splitlines()):
        grid = np.zeros((T,3*N+1),dtype=np.int64)
        for cut,tier,p in prices:
            assert 0 <= cut < 3*N and 1 <= tier <= T and 0 <= p < 10**9
            grid[tier-1,cut+1] += p
        offset = -int(np.sum(grid*caps[:,None]))
        prefix = np.cumsum(grid,axis=1)
        tiers = np.arange(1,T+1)
        for v,start in birth.items():
            offset += int((len(reads[v])*SCALE*tiers+prefix[:,end[v]]-prefix[:,start]).min())
        mins = np.full_like(bounds, infinity)
        for src in product([0], [0,1], *([range(3)]*4)):
            source_born = starts[list(src)] <= time
            legal = source_born.all(axis=0)
            all_classes = []
            for j, born in enumerate(starts):
                used = [i for i,s in enumerate(src) if s==j]
                last = np.maximum.reduce([born, *(time[i] for i in used)])+1
                values = len(used)*SCALE*tiers[:,None]+prefix[:,last]-prefix[:,born]
                all_classes.append((values[2:].min(axis=0),values[:2].min(axis=0)))
            any_cost = sum(np.minimum(cheap,slow) for slow,cheap in all_classes)
            mins[0] = np.minimum(mins[0],np.where(legal,any_cost,infinity))
            for mask in product(range(2),repeat=3):
                eligible = legal.copy()
                cheap_births = [starts[j] for j in range(3) if mask[j]]
                if cheap_births:
                    first_cheap = np.minimum.reduce(cheap_births)
                    for i in range(2,6):
                        if not mask[src[i]]:
                            eligible &= time[i] < first_cheap
                cost = sum(all_classes[j][cheap] for j,cheap in enumerate(mask))
                mins[1] = np.minimum(mins[1],np.where(eligible,cost,infinity))
        bounds = np.maximum(bounds, offset+mins)
    computed = -np.floor_divide(-bounds,SCALE)
    assert len(pairs)==9316
    assert tuple(computed.min(axis=1))==(665,667)
    assert pairs[computed[0]==665].tolist()==[[85,85]]
    native_path = ROOT/'certified-bounds.txt'
    if native_path.exists():
        native = np.loadtxt(native_path,dtype=np.int64)
        assert np.array_equal(native,np.column_stack([pairs,bounds.T]))
    print('Solver-free lower bounds',tuple(computed.min(axis=1)),
          'placements at unrestricted lower bound 665',pairs[computed[0]==665].tolist())
    return computed

def physical(path, threshold=4):
    lines = path.read_text().splitlines()
    state = dict(zip(map(int,lines[0].split(',')),range(32),strict=True))
    seen = False
    pending = None
    debit = []
    for i,line in enumerate(lines[1:-1],1):
        op, args = line.split()
        dst,*src = map(int,args.split(','))
        is_cheap = any(a<=threshold and v==TARGET for a,v in state.items())
        seen |= is_cheap
        if seen and not is_cheap and pending is None:
            pending = (i-1,None)
        if op=='mul' and TARGET in [state[a] for a in src] and pending is not None:
            loss,entry = pending
            addr = next(a for a in src if state[a]==TARGET)
            assert entry is not None or addr>threshold
            debit.append((loss,entry,i,addr))
            pending = None
            # A slow use pays once per absence episode.
            seen = is_cheap
        state[dst] = state[src[0]] if op=='copy' else None
        after = any(a<=threshold and v==TARGET for a,v in state.items())
        if pending is not None and after and not is_cheap:
            pending = (pending[0],i)
    return debit

def main():
    replay_prices()
    from matmul import score_4x4
    for name, expected_cost, expected_debit in [
        ('witness-85-85-any.ir',665,[(88,None,103,9)]),
        ('witness-84-124-zero.ir',667,[]),
    ]:
        path = ROOT/name
        debit = physical(path)
        score = score_4x4(path.read_text())
        assert score==expected_cost and debit==expected_debit
        print(name,score,debit)

if __name__ == '__main__':
    main()
