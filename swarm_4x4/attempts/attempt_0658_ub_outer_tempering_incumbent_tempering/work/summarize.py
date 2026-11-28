from collections import Counter
from csv import DictReader
from pathlib import Path
import json

from audit import work

def read_jsonl(path):
    if path.is_file():
        return [json.loads(line) for line in path.read_text().splitlines() if line]
    return []

def seconds(rows):
    return sum(row['seconds'] for row in rows)

def section(lines):
    return '\n'.join(lines) + '\n'

def main():
    with (work / 'run_metrics.tsv').open() as stream:
        runs = list(DictReader(stream, dialect='excel-tab'))
    validation = {}
    for name in ('pilot', 'matched', 'route', 'restart', 'selected'):
        for result in read_jsonl(work / f'{name}-check.jsonl'):
            name = Path(result['file']).stem
            assert result['evaluator']['ub']['ok']
            validation[name] = result
    exact = {}
    for name in ('best', 'route-early', 'route-incumbent', 'restart', 'final'):
        for row in read_jsonl(work / f'{name}-polish.jsonl'):
            exact[row['file']] = row

    lines = []
    families = ('incumbent', 'a-adjoint', 'b-adjoint')
    best = {}
    for family in families:
        direct = [entry['evaluator']['ub']['ub_score'] for name, entry in validation.items()
                  if name.split('-', 1)[0] in ('pilot', 'matched', 'route', 'restart') and f'-{family}' in name]
        polished = [entry['score'] for name, entry in exact.items() if f'-{family}' in name and 'score' in entry]
        if direct:
            best[family] = min(direct + polished)
    assert set(best) == set(families)

    score_list = ', '.join(str(best[f]) for f in families)
    decision = 'The incumbent is retained.' if min(best.values()) >= 664 else 'A strictly improved witness was found.'
    lines.append(f'RESULT       Best canonical scores were {score_list} for the incumbent, A-leg and B-leg families, respectively. {decision}')
    lines.append('CHANGE       Native compound search starts from frozen 664 and the 665 adjoint programs from attempts 353 and 543. Their orders differ at 29–34 product positions and their capture cuts differ for 23–29 products. The orders remain distinct under tensor-axis and coordinate permutations.')
    lines.append('             Mode 4 couples a semantic block shift with restaging. Mode 5 targets both operand routes of one multiplication. Mode 6 mixes both compounds and restarts from a pool of structurally distinct near-best schedules. These whole-program trajectories use a new neighborhood relative to attempt 621’s archive joins.')
    lines.append('CHECKS       Columns are run, seed, sector, elapsed s, attempted moves, repeated proposal states, unique screens/s, native full symbolic checks and canonical best including exact allocation of sampled finalists.')
    for run in runs:
        experiment, seed, sector, dt, moves, repeats, rate, native = (run[k] for k in (
            'experiment', 'seed', 'sector', 'seconds', 'attempted_moves', 'repeated_states',
            'unique_per_second', 'native_full_checks'))
        prefix = f'{experiment}-{sector}'
        key = prefix + '-best'
        if key not in validation:
            continue
        direct = validation[key]['evaluator']['ub']['ub_score']
        assert direct == int(run['best'])
        score = min([direct, *(v['score'] for k, v in exact.items() if k.startswith(prefix) and 'score' in v)])
        lines.append(f'             {experiment} {seed} {sector} {float(dt):.3f} {moves} {repeats} {float(rate):.0f} {native} {score}')
    counts = Counter(row['status'] for row in exact.values())
    status = ', '.join(f'{count} {state}' for state, count in sorted(counts.items()))
    lines.append(f'             {len(validation)} locked Python scorer/fuzzer invocations took {seconds(validation.values()):.3f} s total. Exact eight-tier allocation ran {len(exact)} distinct file checks ({status}) in {seconds(exact.values()):.3f} solver-call wall seconds.')
    gains = Counter(row['direct'] - row['score'] for row in exact.values() if 'score' in row)
    if gains[1] or gains[2]:
        lines.append(f'             Exact allocation saved one read-cost unit on {gains[1]} traces and two on {gains[2]}.')
    lines.append('             Cached Lean replay on a changed 664 incumbent-sector trace gave 450–664 and axioms_ok=true in 5.20 s. Native builds took 2.59, 3.44 and 8.42 s for modes 4, 5 and 6 respectively.')
    lines.append('             work/run_metrics.tsv records valid screens, accepted repeats where measured, repacks and native full checks. Pilot and matched use physical fingerprints. Route and restart use SSA routes and address tiers modulo same-tier cell permutations.')
    lines.append('DID NOT WORK The first launcher omitted the sector argument and exited 2. The first Lean overlay lacked module links. An initial linked cache gave LB 423, and replay with the frozen attempt 617 cache gave LB 450.')
    if min(best.values()) >= 664:
        lines.append(f'             The adjoint minima were {best["a-adjoint"]} for A-leg and {best["b-adjoint"]} for B-leg. The best changed incumbent-sector schedule tied 664.')
    lines.append('RISKS        Bounded stochastic runs and fixed-trace eight-tier allocation give empirical minima. Repeat counts use per-run 64-bit fingerprints before repack. CPU threads 8 and 9 share a core and overlapped for part of the matched and route batches.')
    lines.append('NEXT LEVER   Jointly retime the consumer packets of both input replicas around one shared multiplication, retaining their relative order within each packet.')
    assert len(lines) <= 40
    staged = work / 'REPORT.next'
    staged.write_text(section(lines))
    staged.replace(work / 'REPORT.md')

if __name__ == '__main__':
    main()
