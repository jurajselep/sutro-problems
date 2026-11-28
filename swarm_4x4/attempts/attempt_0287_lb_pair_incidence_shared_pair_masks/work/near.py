exec(open('work/margins.py').read().split('summary =')[0])
cnt = Counter()
samples = {}
for M in combinations(range(1,16),4):
 H=sum(1<<f for f in M)
 ts=[t for t in range(1,16) if any(S[t] & ~(H|v) == 0 for v in I)]
 A=65534 & ~sum(1<<f for f in range(1,16) if any(hits(f,t) for t in ts))
 Q=sum(1<<f for f in range(1,16) if sum(hits(f,t) for t in ts)==2)
 if p(A)!=1: continue
 Fs={S[t]&~(H|i) for t in range(16) for i in I if S[t]&A}
 single=sum(f for f in Fs if p(f)==1)
 k=(p(single), p(single&Q), bool(single&A), bool(H&A))
 cnt[k]+=1
 samples.setdefault(k,M)
print(cnt)
print(samples)
