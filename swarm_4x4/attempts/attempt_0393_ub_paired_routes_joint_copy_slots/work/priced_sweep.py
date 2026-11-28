"""Use nonnegative rent excess to screen the relaxed fixed-cut cases."""
from sweep import cases, probe
from concurrent.futures import ThreadPoolExecutor

if __name__ == '__main__':
    chosen = {f'priced_{name}': f'{flags} --prices work/prices.json'
              for name, flags in cases.items() if name.startswith(('free', 'wide'))}
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(probe, chosen.items()))
