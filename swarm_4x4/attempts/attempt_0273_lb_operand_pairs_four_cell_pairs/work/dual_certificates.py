"""Emit quotient duals and verify them by parity on every raw wedge option."""
from exterior_probe import ANCHORS, COORDS, PRIOR, insert, json, outputs, stage_events, tier, wedge


def duals(options, targets):
    pivots = {}
    for vector in options:
        insert(pivots, vector)
    independent = []
    for i, value in enumerate(targets):
        if insert(pivots, value):
            independent.append(i)
    rows = {}
    for vector in options:
        insert(rows, vector)
    tags = {key: 0 for key in rows}
    for index, i in enumerate(independent):
        vector = targets[i]
        tag = 1 << index
        while vector and vector.bit_length() - 1 in rows:
            key = vector.bit_length() - 1
            vector ^= rows[key]
            tag ^= tags[key]
        assert vector
        key = vector.bit_length() - 1
        rows[key] = vector
        tags[key] = tag

    def evaluate(vector):
        tag = 0
        for key in sorted(rows, reverse=True):
            if vector >> key & 1:
                vector ^= rows[key]
                tag ^= tags[key]
        return tag

    forms = [0] * len(independent)
    for k in COORDS.values():
        flags = evaluate(1 << k)
        for i in range(len(forms)):
            if flags >> i & 1:
                forms[i] |= 1 << k

    def dot(a, b):
        return (a & b).bit_count() % 2

    for j, form in enumerate(forms):
        assert all(dot(form, g) == 0 for g in options)
        assert all(dot(form, targets[i]) == (j == k) for k, i in enumerate(independent))
    return independent, [hex(f) for f in forms]


if __name__ == "__main__":
    labels168 = json.loads((PRIOR / "relabel.json").read_text())["anchor-168 retimed"]["labels"]
    cover = json.loads((PRIOR / "cover.json").read_text())["anchor-176 retimed"][1]
    labels176 = [a[i] for i in range(4) for a, _ in cover] + [j for _, b in cover for j in b]
    output = {}
    for row, labels, omitted in [(168, labels168, {(0, 2)}), (176, labels176, set())]:
        data = json.loads((ANCHORS / f"anchor-{row}.json").read_text())
        opts = set()
        outside = 0
        for event, (_, a, b) in zip(stage_events(data, "retimed"), data["products"], strict=True):
            if tuple(sorted((tier(a), tier(b)))) in omitted:
                outside += 1
            else:
                opts.update(wedge(u, v) for u, v in event)
        indices, forms = duals(sorted(opts), outputs(labels))
        assert len(indices) > outside
        output[row] = dict(labels=labels, omitted=sorted(omitted), outside=outside,
                           kept_distinct_wedges=len(opts), targets=indices, functional_masks=forms)
    print(json.dumps(output, indent=2))
