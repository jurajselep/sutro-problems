"""Enumerate every original instruction gap for each overlapping pair."""
from collections import Counter
from coalesce import HERE, ea, graph, pairs, moves, rewrite, check


def main():
    for name in ('twin','control','panel_relay','other_twin','relay'):
        p, _ = ea.parse_ir_to_ssa((HERE/f'{name}.ir').read_text())
        roots = graph(p)[0]
        seen = set()
        stats = {pair:Counter() for pair in pairs(p)}
        for a,b,gap,source,_ in moves(p):
            q=rewrite(p,a,b,gap,source)
            if q is None:
                continue
            key=(a,b,tuple(q.ops),q.outputs)
            if key in seen:
                continue
            seen.add(key)
            counts=stats[a,b]
            score,ir,exact=check(q,668)
            counts['exact' if exact else 'bound/status',score,bool(ir)] += 1
            if ir and score<665:
                (HERE/'gaps_gain.ir').write_text(ir)
                print('witness',name,(a,b,gap,source),score,flush=True)
                return
        for (a,b),counts in stats.items():
            print(name,roots[a],(a,b),sum(counts.values()),dict(counts),flush=True)


if __name__=='__main__':
    main()
