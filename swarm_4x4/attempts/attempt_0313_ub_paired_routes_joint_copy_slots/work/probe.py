from boundary import *
control=Trace(W/'control.ir')
for i,k in enumerate(control.order):
 print(i,k, control.ops[k][1])
late=next(W.parent.parent.glob('attempt_0255*/work/pairs_000_seed.ir'))
seed=W/'probe_seed.ir'
seed.write_text(late.read_text())
dual=np.load(late.with_name('tie_pairs_000_dual.npy'))
m=Model(seed,shape(seed))
bound,ready,trunc=enumerate_routes(m,dual,3,665,3500)
print('probe',bound,ready,trunc,len(m.columns),flush=True)
if ready:
 solve(m,665,20,'probe',focus=(29,30),minimize_copies=True)
