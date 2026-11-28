"""Target-coordinate branching for the same common-pencil test."""
from collections import Counter


def solve(domains, target, limit, span, reduce_form, support):
    """Return a supporting choice, visited nodes, and whether search was exhausted."""
    visits = 0
    exhausted = True
    chosen = [None] * len(domains)

    def visit(remaining, basis):
        nonlocal visits, exhausted
        if visits == limit:
            exhausted = False
            return None
        visits += 1
        residual = span(reduce_form(row, basis) for _, row in target)
        if not residual:
            return tuple(value if value is not None else domain[0]
                         for value, domain in zip(chosen, domains, strict=True))
        if len(residual) > len(remaining):
            return None
        coordinates = 0
        for _, row in residual:
            coordinates |= row
        candidates = []
        counts = Counter()
        seen = set()
        pooled = []
        for event in remaining:
            domain = domains[event]
            if domain in seen:
                continue
            seen.add(domain)
            by_residue = {}
            for option in domain:
                residue = reduce_form(option, basis)
                if residue:
                    by_residue.setdefault(residue, option)
            for residue, option in by_residue.items():
                pooled.append(residue)
                candidates.append((event, option, residue))
                counts.update(support(residue & coordinates))
        pool_basis = span(pooled)
        if any(reduce_form(row, pool_basis) for _, row in residual):
            return None
        pivot = min(support(coordinates), key=lambda i: counts[i])
        for event, option, residue in candidates:
            if not ((residue >> pivot) & 1):
                continue
            chosen[event] = option
            witness = visit(tuple(i for i in remaining if i != event),
                            span([residue, *(row for _, row in basis)]))
            chosen[event] = None
            if witness is not None or not exhausted:
                return witness
        return None

    witness = visit(tuple(range(len(domains))), ())
    return witness, visits, exhausted
