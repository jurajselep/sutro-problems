"""Certify each trace after the two extremizing permutations by symbolic execution."""
import csv
import json
from collections import Counter
from cuts import _parse,work,repo
from matmul import score_4x4
def rename(ir,mp):
    inputs,ops,outputs=_parse(ir)
    def addrs(xs):return ','.join(str(mp.get(a,a)) for a in xs)
    return '\n'.join([addrs(inputs),*(op+' '+addrs(args) for op,args in ops),addrs(outputs)])+'\n'
def counts(ir):
    _,ops,outs=_parse(ir);reads=Counter(outs)
    for op,(dst,*args) in ops:
        if op!='copy' and len(args)==1:args.insert(0,dst)
        reads.update(args)
    return reads,outs
records=[]
for row in csv.DictReader((work/'boundaries.csv').open()):
    ir=(repo/row['file']).read_text();reads,outs=counts(ir)
    low=[a for a in outs if a<=25];rem=[a for a in range(1,26) if a not in low];mp=dict(zip(low+rem,range(1,26)))
    out=rename(ir,mp);cost=score_4x4(out);a,b=counts(out)
    er=sum(x>4 for x in b);hi=sum(v for k,v in a.items() if k>25)
    assert hi==int(row['r25']) and er+hi==int(row['fixed25_permutation_exit_sum'])
    xs,ops,ys=_parse(ir);addrs=set(xs)|set(ys)|{x for _,args in ops for x in args}
    # Relabel every physical address (including write-only cells) injectively.
    mp={a:i for i,a in enumerate(sorted(addrs,key=lambda a:(-reads[a],a)),1)}
    out=rename(ir,mp);sorted_cost=score_4x4(out);a,_=counts(out)
    rsum=sum(v*((k>16)+(k>25)) for k,v in a.items());assert rsum==int(row['permutation_Rsum'])
    records.append(dict(file=row['file'],low_output_relabel_score=cost,new_e4=er,r25=hi,
                        frequency_relabel_score=sorted_cost,min_R16_R25=rsum))
(work/'relabels.json').write_text(json.dumps(records,indent=2)+'\n')
print('Verified',2*len(records),'physically relabeled programs using the canonical symbolic scorer.')
