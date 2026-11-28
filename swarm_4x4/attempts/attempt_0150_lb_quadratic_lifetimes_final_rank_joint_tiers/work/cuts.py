"""Joint physical counts at the last full-rank cut for all pure instruction-source reads."""
import csv
from collections import Counter
from functools import cache
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
from subprocess import check_output
import sys

work=Path(__file__).resolve().parent
swarm=work.parents[2]; repo=swarm.parent
sys.path.insert(0,str(next(swarm.glob('attempts/attempt_0111*/work'))))
from probe import annihilator, build, insert, rank_mod, pair_contraction
from matmul.matmul import _parse

def analyze(path):
    score,states,args,kinds,dsts,quad,ends,linear=build(path,with_linear=True)
    inputs,_,outputs=_parse(path.read_text())
    after={}
    for i in reversed(args):
        before=dict(after)
        for v,_ in args[i]:
            if not quad[v]:insert(before,linear[v])
        if len(before)==32 and len(after)<32:
            head=i;break
        after=before
    else:raise AssertionError(path)
    d=annihilator(after)
    @cache
    def port(q):
        return sum(pair_contraction(q,z)<<(32*k) for k,z in enumerate(d))
    assert all(not port(quad[t]) for t in args if t>head and kinds[t]=='mul' and quad[t])
    qout=rank_mod([],map(lambda x:port(quad[x]),ends))
    qnet=rank_mod([port(quad[head])],map(lambda x:port(quad[x]),ends))
    w=32+qnet
    counts=Counter(a for ps in args.values() for _,a in ps)+Counter(outputs)
    prefix=Counter(a for t,ps in args.items() if t<head for _,a in ps)
    pre=lambda n:sum(v for a,v in prefix.items() if a>n)
    cutlive={a:v for a,v in states[head-1].items() if
             v in ends or any(v==y for t,ps in args.items() if t>=head for y,_ in ps)}
    assert len(cutlive)>=w
    r=lambda s:sum(v for a,v in counts.items() if a>s)
    e=sum(a>4 for a in outputs)
    sorted_counts=sorted(counts.values(),reverse=True)
    mr=lambda s:sum(sorted_counts[s:])
    assert all(max(0,w-s)+pre(s)<=r(s) for s in (16,25))
    # The four lightest sites for exit order can be selected from low outputs
    # exactly when >= 4 outputs are already in the first 25 slots.
    low_out=sum(a<=25 for a in outputs)
    e4rel=16-min(4,low_out)
    return dict(file=str(path.relative_to(repo)),score=score,head=head,kind=kinds[head],
        rank_after=len(after),quadratic_rank=qout,width=w,pre16=pre(16),pre25=pre(25),
        live=len(cutlive),r16=r(16),r25=r(25),e4=e,r16_plus_r25=r(16)+r(25),
        e4_plus_r25=e+r(25),cut_Rsum_floor=max(20,pre(16)+w-16)+pre(25)+w-25,
        cut_exit_floor=e+pre(25)+w-25,permutation_Rsum=mr(16)+mr(25),
        fixed25_permutation_exit_sum=e4rel+r(25),distinct_read_addresses=len(counts),
        one_read_addresses=sum(1 for v in counts.values() if v==1))

def survivors():
    src=next(swarm.glob('attempts/attempt_0140*/work/probe447.py'))
    spec=importlib.util.spec_from_file_location('frontier447',src)
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
    raw=check_output([mod.scanner,'joint-reserve','cases','447','--strict-incidence'])
    out={}
    for broad in (False,True):
        keep=[]
        def floor(c,p):
            cond=4*p<152+3*c+(c+3)//4 or broad and p<=38
            return max(120+c+(c+3)//4,121 if p<40 else 120,122+c+c//4 if cond else 0)
        for line in raw.splitlines():
            row=list(map(int,line.split()))
            c,p=row[0],row[7];hs,zs=mod.limits(row);h=floor(c,p)
            if h<=min(hs.values()) and 32-c+2*h<=min(zs.values()):
                keep.append(row)
        out['visible_or_p38' if broad else 'tier147']={'rows':len(keep),'survive_R16_R25':sum(r[11]+r[12]>=31 for r in keep),
            'survive_E4_R25':sum(r[9]+r[12]>=23 for r in keep),
            'triple_histogram':dict(Counter(str((r[9],r[11],r[12])) for r in keep))}
    return out

def main():
    paths=[swarm/'snapshots/snap_0100_adeae94f_cd402534/best_4x4.ir',*[repo/f'matmul/submissions/{x}.ir' for x in ('best_667','best_675','hkkk_ilp_4x4','baseline_4x4','outer_product_4x4')],next(swarm.glob('attempts/attempt_0112*/work/best_r25.ir'))]
    seeds=next(swarm.glob('attempts/attempt_0015_*/work/pt_basins'))
    paths.extend(next(seeds.glob(k)) for k in ('basin_00_*','basin_01_*','basin_03_*','basin_15_*'))
    paths.extend(next(swarm.glob(k)) for k in ('attempts/attempt_0084_*/work/sym_1_strassen.ir','attempts/attempt_0084_*/work/winograd1_8401.ir'))
    data=[analyze(p) for p in paths]
    with (work/'boundaries.csv').open('w') as f:
        w=csv.DictWriter(f,fieldnames=list(data[0]),lineterminator='\n');w.writeheader();w.writerows(data)
    result=survivors()
    (work/'joint447.json').write_text(json.dumps(result,indent=2)+'\n')
    print(json.dumps(result))
    for row in data:
        print(row['file'].split('/')[-1], row['head'], row['width'], row['pre16'],row['pre25'],row['cut_Rsum_floor'],row['r16_plus_r25'],row['e4_plus_r25'],row['permutation_Rsum'])
if __name__=='__main__':main()
