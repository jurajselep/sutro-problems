"""Upper bound with exact short-component tables and relaxed longer components."""
from collections import defaultdict

options = {}
for line in open("work/path_cycle_probe.txt"):
    shape, n, q, score, *tags = line.split()
    key = (shape, int(n), int(q))
    old_score, _ = options.get(key, (-1, []))
    if int(score) > old_score:
        options[key] = (int(score), tags)
for n in range(7, 27):
    # The recurrence uses a nonzero matching minor for either shape.
    options["P", n, 0] = (30 * (n % 2), [])
    options["C", n, 0] = (30 * (1 if n % 2 else 2), [])

# A degree-at-most-two graph has P-D fewer edges than vertices,
# so it must have exactly eleven path components, including single edges.
states = {(0, 0, 0, 0): (0, [])}
for (shape, n, q), (score, tags) in sorted(options.items()):
    next_states = dict(states)
    for (nodes, paths, cycle_nodes, spent), (old_score, witness) in states.items():
        for k in range(1, 49):
            key = (nodes + k*n, paths + k*(shape == "P"),
                   cycle_nodes + k*n*(shape == "C"), spent + k*q)
            if key[0] > 48 or key[1] > 11 or key[2] > 26 or key[3] > 2:
                break
            new_score = old_score + k*score
            if new_score > next_states.get(key, (-1, []))[0]:
                next_states[key] = (new_score, witness + [(shape, n, q, score, tags)]*k)
    states = next_states

by_cycle = defaultdict(lambda: (-1, []))
for (n, p, c, q), row in states.items():
    if (n, p) == (48, 11) and row[0] > by_cycle[c][0]:
        by_cycle[c] = row
for c, (score, witness) in sorted(by_cycle.items()):
    print(c, score, *(witness if score >= 240 else []))
