from pathlib import Path
from subprocess import run
import json

from audit import evaluator, work

def score(entry):
    return entry['score']

if __name__ == '__main__':
    all_exact = []
    for name in ('best', 'route-early', 'route-incumbent', 'restart'):
        path = work / f'{name}-polish.jsonl'
        if path.is_file():
            all_exact.extend(json.loads(line) for line in path.read_text().splitlines())
    eligible = [{'score': row['score'], 'path': work / (Path(row['file']).stem + '-exact.ir')}
                for row in all_exact if 'score' in row]
    for name in ('pilot', 'matched', 'route', 'restart'):
        for line in (work / f'{name}-check.jsonl').read_text().splitlines():
            row = json.loads(line)
            eligible.append({'score': row['evaluator']['ub']['ub_score'], 'path': Path(row['file'])})
    eligible.sort(key=score)
    control = work.parent / 'candidate/best_4x4.ir'
    frozen = (work / 'incumbent.ir').read_bytes()
    report_rows = []
    if eligible and eligible[0]['score'] < 664:
        best = eligible[0]
        actual = best['path'].resolve()
        result = evaluator(actual)
        assert result['evaluator']['ub']['ub_score'] == best['score']
        with (work / 'lean-selected.log').open('w') as output:
            run(['bash', str(work / 'lean-check.sh'), str(actual)], stdout=output, check=True)
        control.write_bytes(actual.read_bytes())
        report_rows.append({'file': str(actual), **result})
    else:
        assert control.read_bytes() == frozen
    report_rows.append({'file': str(control), **evaluator(control)})
    (work / 'selected-check.jsonl').write_text(''.join(json.dumps(row) + '\n' for row in report_rows))
