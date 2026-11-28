from search import *

def tile_product_audit(path, tile, rank):
    text=Path(path).read_text()
    prog,addresses=parse_ir_to_ssa(text)
    rows,inner,cols,_=tile
    a_tile={4*i+k for i,k in it.product(rows,inner)}
    b_tile={16+4*k+j for k,j in it.product(inner,cols)}
    supports={v:{v} for v in range(32)}
    outside=Counter()
    inside=[]
    read_costs=Counter()
    for op in prog.ops:
        if op.code=='copy' and op.srcs[0] in supports:
            supports[op.dest]=supports[op.srcs[0]]
        elif op.code in ('add','sub') and all(s in supports for s in op.srcs):
            supports[op.dest]=supports[op.srcs[0]]|supports[op.srcs[1]]
        elif op.code=='mul':
            a,b=(supports[s] for s in op.srcs)
            if all(v>=16 for v in a):
                a,b=b,a
            assert all(v<16 for v in a) and all(v>=16 for v in b)
            c=sum(addr_cost(addresses[s]) for s in op.srcs)
            if a<=a_tile and b<=b_tile:
                inside.append((sorted(a),sorted(b)))
                read_costs['tile']+=c
            else:
                assert len(a)==len(b)==1
                outside[next(iter(a)),next(iter(b))]+=1
                read_costs['outside']+=c
    assert len(inside)==rank
    expected=Counter({(4*i+k,16+4*k+j):1 for i,k,j in it.product(range(4),repeat=3)
                     if not (i in rows and k in inner and j in cols)})
    assert outside==expected
    print(path,verify_and_score_ir(text),breakdown(text),dict(read_costs))
    print('tile products',inside)

if __name__=='__main__':
    tile=sorted(tiles,key=lambda t:max(t[3])-min(t[3]))[int(sys.argv[1])]
    for level in ('work/incumbent.ir',sys.argv[2]):
        tile_product_audit(level,tile,8 if level=='work/incumbent.ir' else 7)
    prog,_=parse_ir_to_ssa(Path(sys.argv[2]).read_text())
    for ntier in (7,8):
        _,value,exact=solve_tier_exact(prog,max_tier=ntier,need_assignment=False,time_limit=8)
        print('fixed trace',ntier,value,exact)
