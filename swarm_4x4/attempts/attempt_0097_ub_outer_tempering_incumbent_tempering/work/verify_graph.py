"""Check saved graph orders, spanning edges, and every scored IR emission."""
import argparse
import gzip
from array import array
from collections import Counter
from pathlib import Path

from exact_alloc import decompile_semantics, parse_ir_to_ssa, verify_and_score_ir

parser=argparse.ArgumentParser()
parser.add_argument("prefix",type=Path,nargs="+")
args=parser.parse_args()
all_orders=set()
for prefix in args.prefix:
    orders_file=prefix.with_suffix(".orders")
    edges_file=prefix.with_suffix(".edges")
    parents=array('i',[-1])
    depths=array('i',[0])
    checked=Counter()
    for line in edges_file.read_text().splitlines():
        if line.startswith("exit "):
            _,parent,kind,cost,path,_=line.split()
            assert verify_and_score_ir(Path(path).read_text())==int(cost)
            checked["exit"]+=1
            continue
        a,b,kind,fresh=map(int,line.split())
        assert a!=b and a<len(parents)
        if fresh:
            assert b==len(parents), (a,b,len(parents))
            parents.append(a)
            depths.append(1+depths[a])
        else:
            assert b<len(parents),(a,b,len(parents))
        checked["edges"]+=1
        checked[f"move_{kind}"]+=1
    compressed=orders_file.with_suffix(".orders.gz")
    if orders_file.exists() or compressed.exists():
        data=orders_file.read_bytes() if orders_file.exists() else gzip.decompress(compressed.read_bytes())
        assert len(data)==224*len(parents),(len(data),len(parents))
        orders={data[i:i+224] for i in range(0,len(data),224)}
        assert len(orders)==len(parents),len(orders)
        checked["cross_run_order_overlap"]=len(all_orders & orders)
        all_orders |= orders
    seen_pool=set()
    for row in prefix.with_suffix(".pool").read_text().splitlines():
        path,cost,parent,kind=row.split()
        assert int(parent)<len(parents)
        raw=Path(path).read_text()
        score=verify_and_score_ir(raw)
        assert score==int(cost),(path,score,cost)
        prog,_=parse_ir_to_ssa(raw)
        tags=decompile_semantics(prog)
        signature=tuple(tags[op.dest] for op in prog.ops if op.code!="copy")
        assert signature not in seen_pool,path
        seen_pool.add(signature)
        checked["scored_ir"]+=1
        checked[f"score_{score}"]+=1
    print(prefix, "vertices",len(parents),"depth",max(depths),dict(checked),flush=True)
print("union of persisted orders",len(all_orders),flush=True)
