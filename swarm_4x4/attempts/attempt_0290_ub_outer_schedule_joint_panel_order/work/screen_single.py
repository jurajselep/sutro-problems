"""Exhaust the single-block orders at cutoff 664 using integer dual replay."""
from probe import *
from duals import intervals, apply, prices

entries={}
for order,metadata in trials():
    if order not in entries or entries[order]['gain']<metadata['gain']:
        entries[order]=metadata
bank=[prices(identity)]
counts=Counter()
for idx,order in enumerate(entries,1):
    bounds=intervals(order)
    if any(apply(order,*bounds,cert)>664 for cert in bank):
        counts['transported dual']+=1
    else:
        cert=prices(order)
        if apply(order,*bounds,cert)>664:
            counts['fresh dual']+=1
            if len(bank)>=8:
                bank.pop(1)
            bank.append(cert)
        else:
            score,ir=allocate(order,True,3)
            counts[score]+=1
            if score is not None and score<=664:
                save('single_improving',score,ir,order,entries[order])
                print('improvement',score,flush=True)
                break
    if idx%1000==0:
        print('progress',idx,dict(counts),flush=True)
print('counts',dict(counts),flush=True)
