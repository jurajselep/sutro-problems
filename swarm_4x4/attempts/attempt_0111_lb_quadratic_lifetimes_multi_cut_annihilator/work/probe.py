"""Measure full-annihilator port ranks at each suffix multiplication-rank drop."""
import argparse
import csv
import sys
from functools import cache
from itertools import combinations
from pathlib import Path

WORK = Path(__file__).resolve().parent
SWARM = WORK.parents[2]
REPO = SWARM.parent
source = next((SWARM / 'attempts').glob('attempt_0098_*/work/dependency_paths.py'))
sys.path.insert(0, str(source.parent))
from dependency_paths import bits, build, insert, rank_mod
from rank_loss_cut import pair_contraction


def annihilator(rows):
    null = []
    for free in range(32):
        if free+1 in rows:
            continue
        v = 1 << free
        for pivot,row in sorted(rows.items()):
            if (v & row).bit_count() % 2:
                v ^= 1 << (pivot-1)
        assert all((r & v).bit_count() % 2 == 0 for r in rows.values())
        null.append(v)
    assert rank_mod([],null)+len(rows)==32
    return null


def load(path):
    cost,states,args,kinds,dsts,quad,ends,lin = build(path,with_linear=True)
    active = [i for i in kinds if kinds[i]=='mul' and quad[i]]
    prefix = [0]
    for parents in args.values():
        prefix.append(prefix[-1]+sum(a>25 for _,a in parents))
    total = prefix[-1]+sum(a>25 for a,v in states[-1].items() if v in ends)
    critical=[]
    later = {}
    for i in reversed(active):
        future = dict(later)
        for v,_ in args[i]:
            insert(later,lin[v])
        if len(later)>len(future):
            critical.append((i,dict(later),future))
    cutrows=[]
    for i,after_including,after_excluding in reversed(critical):
        duals=annihilator(after_excluding)
        @cache
        def project(q):
            return sum(pair_contraction(q,h) << (32*j) for j,h in enumerate(duals))
        seed=project(quad[i]); assert seed
        assert all(not project(quad[t]) for t in active if t>i)
        future_reads={v for t,parents in args.items() if t>=i for v,_ in parents}
        live={a:v for a,v in states[i-1].items() if v in future_reads or v in ends}
        pure=rank_mod([], [lin[v] for v in future_reads if not quad[v]])
        target_vectors = [project(quad[v]) for v in ends]
        output_rank = rank_mod([], target_vectors)
        qrank = rank_mod([seed], target_vectors)
        # The annihilator forces both X and X^T to vanish on these projected
        # row and column directions in the kernel of the output map X -> C(X).
        left = [sum(((h >> (4*i+k)) & 1) << i for i in range(4)) for h in duals for k in range(4)]
        right = [(h >> (16+4*k)) & 15 for h in duals for k in range(4)]
        a, b = rank_mod([], left), rank_mod([], right)
        assert output_rank == 16-(4-a)*(4-b)
        width=pure+qrank
        # Check against the joint port rank of the physical boundary values.
        offset=32*len(duals)
        boundary=[lin[v]<<offset | project(quad[v]) for v in live.values()]
        assert width<=rank_mod([seed],boundary)<=len(live)
        pre=prefix[i-1]; high=sum(a>25 for a in live)
        floor=pre+max(0,width-25)
        assert width-25<=high<=total-pre and floor<=total
        cutrows.append(dict(gate=i,rank_before=len(after_including),rank_after=len(after_excluding),ann=len(duals),left_rank=a,right_rank=b,pure=pure,output_rank=output_rank,outputs_mod_seed=qrank,width=width,
            live=len(live),high_live=high,pre25=pre,suffix25=total-pre,floor25=floor))
    widths=[r for r in cutrows if r['width']>=35]
    pairs=[]
    for left,right in combinations(widths,2):
        lo,hi=left['gate'],right['gate']; old={}
        for i in active:
            if lo<i<hi:
                for v,_ in args[i]: insert(old,lin[v])
        # Only the first interval gate can now add a port outside the initial read span.
        duals=annihilator(old)
        @cache
        def port(v):
            return lin[v] << (32*len(duals)) | sum(pair_contraction(quad[v],h)<<(32*j) for j,h in enumerate(duals))
        received={v for t,parents in args.items() if lo<=t<hi for v,_ in parents}
        rank=rank_mod([port(lo)], [port(v) for v in received]); forced=max(0,rank-25)
        actual=prefix[hi-1]-prefix[lo-1]
        assert forced<=actual
        pairs.append(dict(left=lo,right=hi,width1=left['width'],width2=right['width'],middle_rank=rank,middle_floor=forced,middle_high=actual,
                          two_interval_floor=prefix[lo-1]+forced+max(0,right['width']-25)))
    return cost,total,cutrows,pairs


def main():
    default=[SWARM/'snapshots/snap_0100_adeae94f_cd402534/best_4x4.ir',*[REPO/f'matmul/submissions/{k}.ir' for k in ('best_667','best_675','hkkk_ilp_4x4','baseline_4x4','outer_product_4x4')]]
    seeds=next((SWARM/'attempts').glob('attempt_0015_*/work/pt_basins'))
    default.extend(next(seeds.glob(k)) for k in ('basin_00_*','basin_01_*','basin_03_*','basin_15_*'))
    default.extend(next((SWARM/'attempts').glob(k)) for k in ('attempt_0084_*/work/sym_1_strassen.ir','attempt_0084_*/work/winograd1_8401.ir'))
    parser=argparse.ArgumentParser();parser.add_argument('ir',nargs='*',type=Path);args=parser.parse_args()
    cuts=[]; pairs=[]
    for path in args.ir or default:
        name=str(path.resolve().relative_to(REPO)); cost,total,cs,ps=load(path)
        cuts.extend(dict(path=name,score=cost,**r) for r in cs)
        pairs.extend(dict(path=name,score=cost,**r) for r in ps)
        zero=sum(p['middle_high']==0 for p in ps)
        print(path.name,cost,'R25',total,'drops',len(cs),'max_width',max(r['width'] for r in cs),'max_floor',max(r['floor25'] for r in cs),'wide_cuts',sum(r['width']>=35 for r in cs),'no_high_read_pairs',zero,'positive_interval_floors',sum(p['middle_floor']>0 for p in ps))
    for file,rows in [('cuts.csv',cuts),('pairs.csv',pairs)]:
        if rows:
            with (WORK/file).open('w') as out:
                writer = csv.DictWriter(out, fieldnames=list(rows[0]), lineterminator="\n")
                writer.writeheader()
                writer.writerows(rows)

if __name__=='__main__': main()
