from pathlib import Path
import re
W=Path(__file__).resolve().parent
def get(log):
    return (W/(log+'.log')).read_text()
def progress(log):
    s=get(log)
    match=re.search(r'FINAL (\d+) (\d+) ',s)
    if match:
        count,cost=map(int,match.groups())
        return f'{count} tested, best witness {cost}' if cost<1000 else f'{count} tested, minimum bound {min(map(int,re.findall(r"(\d+):",s.splitlines()[-1])))}'
    checkpoints=re.findall(r'^progress (\d+) (\d+) (\d+)$',s,re.M)
    if checkpoints:
        count,witness,bound=checkpoints[-1]
        return f'{count} tested at the last checkpoint, minimum reported bound {bound}'
    return 'scan incomplete at the time of this report'
def forks(log):
    s=get(log)
    done=re.findall(r'^done .* allocated (\d+) min (\d+)',s,re.M)
    if done:
        return f'{done[-1][0]} completed allocations, minimum {done[-1][1]}'
    return 'scan incomplete at the time of this report'
hist='\n'.join(get(f) for f in ['hist71','native_hist','contrast_hist'])
ex=hist.count('excluded exact dual')
inc=hist.count('inconclusive,')
report=f"""RESULT       Best changed trace scores 665, tied with the frozen incumbent. The submission IR is the frozen 665.
CHANGE       Displaced two product/reduction packets at a time and changed local reduction trees or replica routing. The tighter late scan, early stage permutation and fork exchange target competing partials. The native run also moves retained input-replica uses. Promising traces went through exact per-tier allocation.
CHECKS       The frozen allocation LP and rational dual give 665. Canonical scoring, independent symbolic and 40 poisoned-buffer checks, and cached Lean verify work/local7102.ir and work/columns7107.ir at 665. The Lean theorem depends only on propext, Classical.choice and Quot.sound.
DID NOT WORK The three attempt-0054 Rust control passes screened 1,624,752 rotations each, independently checked 72 shortlist orders, and gave per-pass allocation LP minima of 671, 676 and 670. The broad sampler's 1,746 distinct shortlisted allocations reached 666.
             The tight late search generated 3,706 distinct traces, allocated or bounded 2,200, and found 53 distinct arithmetic ties. Composition tested 1,014 traces at 665. Splicing with attempt 0062 tested 86 traces and reached 665.
             The annealer reached 665 over 11,431,415 proposals. Exact recoloring of 397 native traces also reached 665. Six restricted CP-SAT windows pinned to the incumbent outside their active region were infeasible at 664.
             Early B-column permutations and paired reassociation gave 665 across 470 tests. Early packet scan: {progress('local7105')}. Adjacent B-stage overlap: {progress('boundary')}.
             Paired replica fork scan: {forks('fork_exchange')}. Delayed replica fork scan: {forks('delayed_fork')}. The copy-history allocator replayed {ex} integer dual exclusions of 664. {inc} pricing runs ended inconclusively at the iteration cap.
RISKS        Screening, pinned tiers and bounded neighborhoods leave other orders open. The copy-history relaxation permits transient occupancy beyond physical address capacities. Its integer duals cover only their respective fixed arithmetic orders.
NEXT LEVER   Enumerate delayed second replicas jointly with two adjacent B-column staging orders, keeping alternate copy and arithmetic states when their costs tie.
"""
(W/'REPORT.md').write_text(report)
