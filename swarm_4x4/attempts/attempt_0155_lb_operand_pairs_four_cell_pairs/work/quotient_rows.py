"""Seventh-write quotient rank test using dimension inequalities, no kernel enumeration."""
from functools import lru_cache
from pathlib import Path
import csv

LW = (0, 8, 12, 16, 16, 20, 20, 24, 24, 24, 28, 28, 28, 32, 32, 32, 32)
SHAPES = [(a, b) for a in range(1, 5) for b in range(a, 5)]

def panel(a, b, q, coupled):
    """a and b are the numbers of missing A and B coordinates in one panel."""
    quotient = max(0, a - q//4) + max(0, b - q//4)
    retained_b = max(0, 4 - b - q//a) if a else 0
    retained_a = max(0, 4 - a - q//b) if b else 0
    if not coupled or not (a and b):
        return quotient + retained_a + retained_b
    # The two lost retained subspaces consume disjoint coefficient constraints.
    retained_loss = max(da + db for da in range(5-a) for db in range(5-b)
                        if b*da + a*db <= q)
    return quotient + 8 - a - b - retained_loss

@lru_cache(None)
def four_panels(a, b, missing, q, coupled, count=4):
    """Minimize over all distributions of missing coordinates among panels."""
    if count == 0:
        return 0 if missing <= 0 else 33
    return min(panel(i, j, q, coupled) + four_panels(a, b, missing-i-j, q, coupled, count-1)
               for i in range(a+1) for j in range(b+1))

@lru_cache(None)
def mixed_panels(a, b, missing, r, c, count=4):
    """Retain the common row and column images of the correction-free kernel."""
    if count == 0:
        return 0 if missing <= 0 else 33
    demands = []
    for i in range(a+1):
        for j in range(b+1):
            rank_a = 4 if j else max(i, r)
            rank_b = 4 if i else max(j, c)
            demands.append(rank_a + rank_b + mixed_panels(a, b, missing-i-j, r, c, count-1))
    return min(demands)

@lru_cache(None)
def mixed_floor(a, b, missing, remaining):
    return min(mixed_panels(a, b, missing, r, c)
               for r in range(5) for c in range(5) if r*c >= remaining)

@lru_cache(None)
def screen(allowance, q4, mode, cut=7):
    suffix = 17-cut
    best = None
    for q in range(min(q4, 10)+1):
        for w1 in range(max(0, LW[cut]-4), allowance+1):
            w2 = allowance-w1
            for effective in range(min(4+q, suffix)+1):
                slots = 4+q+w2-effective
                if slots < LW[suffix-effective]:
                    continue
                for rows, cols in SHAPES:
                    if rows*cols < cut or 4*(rows+cols) > 4+w1:
                        continue
                    missing = max(0, 28-w1)
                    rank = four_panels(4-rows, 4-cols, missing, 0 if mode in ("anchored", "mixed") else q, mode == "coupled")
                    if mode == "mixed":
                        rank = mixed_floor(4-rows, 4-cols, missing, suffix-effective)
                    trial = (rank-slots, q, w1, effective, rows, cols, rank, slots)
                    if best is None or trial < best:
                        best = trial
    return best

def snapshot137(row):
    c, n0, n1, _, m4, _, _, products, _, _, _, _, _, reserve = row
    incidence = 120 + c + (c+3)//4
    combined = n0 + m4 + 36 + 2*reserve + 4*products
    hall = c + 2*(4 + m4 + n0 + reserve) + 4*products
    paired = 4 + m4 + n1 + reserve + 2*products
    return (combined >= 2*incidence and hall >= 32 + 2*incidence
            and (products >= 40 or (combined >= 242 and paired >= 121)))

def main():
    directory = Path(__file__).parent
    source = (directory / 'rank_loss444.tsv').read_text().splitlines()
    (directory / 'snapshot137_444.tsv').write_text(
        ''.join(line+'\n' for line in source if snapshot137(tuple(map(int, line.split())))))
    for data in sorted(directory.glob('*.tsv')):
        if data.name.startswith('quotient_'):
            continue
        rows = [tuple(map(int, line.split())) for line in data.read_text().splitlines()]
        kept = [0, 0, 0, 0, 0, 0]
        with data.with_name(f'quotient_{data.stem}.csv').open('w') as output:
            writer = csv.writer(output)
            writer.writerow(['row','c','n0','n1','n4','m4','q4','t0','p','q1','e4','r9','r16','r25','d',
                             'uncoupled_margin','coupled_margin','anchored_margin','mixed_margin','best_cut','best_cut_margin','q','w1','effective','rows','cols','rank','slots'])
            for index, row in enumerate(rows, 1):
                arguments = (3*row[3] + row[4]-56, row[5])
                uncoupled = screen(*arguments, "uncoupled")
                coupled = screen(*arguments, "coupled")
                anchored = screen(*arguments, "anchored")
                trial = screen(*arguments, "mixed")
                best_cut, best_trial = max(((cut, screen(*arguments, "mixed", cut))
                                            for cut in range(1, 17)),
                                           key=lambda item: item[1][0] if item[1] else 33)
                writer.writerow([index, *row, uncoupled[0] if uncoupled else '',
                                 coupled[0] if coupled else '', anchored[0] if anchored else '',
                                 trial[0] if trial else '', best_cut,
                                 best_trial[0] if best_trial else 'LW infeasible',
                                 *(trial[1:] if trial else ['LW infeasible'])])
                kept[0] += trial is not None
                kept[1] += uncoupled is not None and uncoupled[0] <= 0
                kept[2] += coupled is not None and coupled[0] <= 0
                kept[3] += anchored is not None and anchored[0] <= 0
                kept[4] += trial is not None and trial[0] <= 0
                kept[5] += best_trial is not None and best_trial[0] <= 0
        print(f'{data.name}: {len(rows)} total, {kept[0]} LW, {kept[1]} uncoupled, {kept[2]} coupled, {kept[3]} anchored, {kept[4]} mixed, {kept[5]} all cuts')

if __name__ == '__main__':
    main()
