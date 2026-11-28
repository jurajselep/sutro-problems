from csv import DictWriter
from pathlib import Path
import sys

work = Path(__file__).resolve().parent
fields = [
    'experiment', 'seed', 'sector', 'mode', 'cost', 'seconds',
    'attempted_moves', 'compounds', 'checked', 'valid', 'repeated_states',
    'unique_screens', 'unique_per_second', 'accepted', 'accepted_repeats',
    'neutral_compounds', 'repacks', 'targeted_moves', 'basin_restarts',
    'native_full_checks', 'best', 'distinct', 'copies',
]

def pairs(line):
    return {key: value for key, value in (item.split('=', 1) for item in line.split() if '=' in item)}

if __name__ == '__main__':
    writer = DictWriter(sys.stdout, fields, dialect='excel-tab', extrasaction='ignore', lineterminator='\n')
    writer.writeheader()
    for experiment in ('pilot', 'matched', 'route', 'restart'):
        for path in sorted(work.glob(f'{experiment}-*.log')):
            lines = path.read_text().splitlines()
            if not lines or not lines[-1].startswith('DONE '):
                continue
            start, end = pairs(lines[0]), pairs(lines[-1])
            assert int(end['unique_screens']) + int(end['repeated_states']) == int(end['valid'])
            assert int(end['valid']) <= int(end['checked']) <= int(end['attempted_moves'])
            writer.writerow({'experiment': experiment, **start, **end})
