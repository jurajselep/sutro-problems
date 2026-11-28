"""Optimistic gate count with all high-original captures rerouted to cheap cells."""
from itertools import product
import json

from one_touch import ROOT, replay


def destination_options(record, steps, tags, captures):
    first_read = {}
    last_write = {}
    events = record['events']
    for index, (_, dst, sources, *_) in enumerate(events):
        for source in sources:
            first_read.setdefault(source, index)
        if dst in record['exits'] and index not in steps:
            last_write[dst] = index
    assert set(last_write) == set(record['exits'])
    result = {}
    for addr, item in captures.items():
        step, op, destination = item['capture']
        assert op == 'copy'
        index = step - 1
        result[addr] = {
            dest: upper_bound(events, steps, tags, index, dest)
            for dest in {*range(1, 26), destination}
            if (dest not in record['inputs'] or first_read[dest] <= index)
            and (dest not in last_write or last_write[dest] > index)
        }
    return result


def possible_output_tags(events, exits, capture_steps):
    live = {address: 1 << index for index, address in enumerate(exits)}
    tags = {}
    for index in reversed(range(len(events))):
        if index in capture_steps:
            continue
        op, dst, sources, *_ = events[index]
        demand = live.pop(dst, 0)
        if op == 'mul':
            tags[index] = demand
        else:
            for source in sources:
                live[source] = live.get(source, 0) | demand
    return tags


def upper_bound(events, capture_steps, tags, step, address):
    # Union of possible coefficient locations. Other high-original captures
    # read unmodified originals, so their values are independent of this input.
    # Ignoring their overwrites can only grow this union.
    carriers = {address}
    hits = 0
    output_mask = 0
    for index in range(step + 1, len(events)):
        if index in capture_steps:
            continue
        op, dst, sources, *_ = events[index]
        used = any(src in carriers for src in sources)
        carriers.discard(dst)
        if op == 'mul':
            if used and tags[index]:
                hits += 1
                output_mask |= tags[index]
        elif used:
            carriers.add(dst)
    return min(hits, output_mask.bit_count())


def main():
    trace_file = next(ROOT.parent.parent.glob('attempt_0323_*/work/traces448.json'))
    records = json.loads(trace_file.read_text())['paths']
    survivors = 0
    exact_survivors = 0
    results = []
    for path, record in enumerate(records, 1):
        events = record['events']
        captures = replay(record['inputs'], record['exits'], events)
        steps = {item['capture'][0] - 1 for item in captures.values()}
        tags = possible_output_tags(events, record['exits'], steps)
        options = destination_options(record, steps, tags, captures)
        bounds = {addr: max(choices.values(), default=0) for addr, choices in options.items()}
        failures = sum(bound < 4 for bound in bounds.values())
        survivors += failures == 0
        domains = {a: [d for d, ub in choices.items() if ub >= 4]
                   for a, choices in options.items()}
        checked = 0
        passing = []
        best_min_rank = 0
        for destinations in product(*domains.values()):
            rerouted = [event.copy() for event in events]
            for a, dest in zip(domains, destinations):
                step = captures[a]['capture'][0] - 1
                rerouted[step][1] = dest
            ranks = replay(record['inputs'], record['exits'], rerouted)
            assert set(ranks) == set(captures)
            min_rank = min(item['output_derivative_rank'] for item in ranks.values())
            checked += 1
            best_min_rank = max(best_min_rank, min_rank)
            if min_rank >= 4:
                passing.append(dict(zip(domains, destinations)))
        exact_survivors += bool(passing)
        results.append({'path': path, 'bounds': bounds, 'failure_count': failures,
                        'domains': domains, 'checked': checked, 'witnesses': passing,
                        'best_min_rank': best_min_rank})
        print(f'path {path:2d}: bounds {sorted(bounds.values())}, {failures} below four')
        if checked:
            print(f'  exact replays: {checked}, passing: {len(passing)}, best minimum rank: {best_min_rank}')
    (ROOT / 'capture_reroute.json').write_text(json.dumps(results, indent=2) + '\n')
    print(f'optimistic capture-reroute survivors: {survivors}/{len(records)}')
    print(f'exact capture-reroute survivors: {exact_survivors}/{len(records)}')


if __name__ == '__main__':
    main()
