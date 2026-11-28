"""Look for admissible odd-order path components, modulo GL(4, 2)."""
def choices(basis):
    span = [0]
    for b in basis:
        span += [x ^ b for x in span]
    return span[1:] + ([1 << len(basis)] if len(basis) < 4 else [])

def extend(seq, basis, runs):
    for t in choices(basis):
        if seq and seq[-1] == t:
            continue
        selected = tuple((f & t).bit_count() % 2 for f in range(16))
        if any(not active and run and run % 2 == 0
               for active, run in zip(selected, runs)):
            continue
        yield (seq + (t,),
               basis + (t,) if t == 1 << len(basis) else basis,
               tuple(run + 1 if active else 0 for active, run in zip(selected, runs)))

states = [((), (), (0,) * 16)]
for length in range(1, 13):
    states = [child for s in states for child in extend(*s)]
    legal = [s[0] for s in states if all(n == 0 or n % 2 == 1 for n in s[2])]
    print(length + 1, len(states), len(legal), legal[:5], flush=True)
