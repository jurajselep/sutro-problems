"""Reconstruct the best distinct packet traces at a chosen seam."""
import ast
import re
import sys
import probe

def from_logs(seam):
    scores = {}
    for family in ('closures','delays'):
        for line in (probe.WORK/f'{family}.log').read_text().splitlines():
            match = re.fullmatch(r'probe (\(.*\)) (\d+) True',line)
            if not match:
                continue
            info = ast.literal_eval(match[1])
            if info[0] != seam:
                continue
            if family == 'closures':
                order = probe.lift(info[1],info[2])
            else:
                _,cut,roots = info
                packet = set(roots)
                for i in range(probe.panels[seam][0],cut):
                    if probe.deps[i] & packet:
                        packet.add(i)
                order = (tuple(i for i in probe.identity[:cut] if i not in packet)
                         + tuple(sorted(packet)) + probe.identity[cut:])
            scores[order] = int(match[2])
    return sorted(scores,key=lambda o:(scores[o],o))

if __name__ == '__main__':
    seam,count = map(int,sys.argv[1:])
    names = []
    for i,order in enumerate(from_logs(seam)[:count]):
        label = f'anchor{seam}-{i}'
        (probe.WORK/f'{label}.order').write_text(' '.join(map(str,order))+'\n')
        names.append(label)
    print(*names)
