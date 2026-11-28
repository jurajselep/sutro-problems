"""Cap degree-four branch by exact forbidden major characters and paid loss."""
import json
from itertools import combinations_with_replacement
from pathlib import Path
import subprocess

work = Path(__file__).resolve().parent
project = work.parents[2]
base = (work / 'frontier_rank.rs').read_text()
patterns = set()
for tags in combinations_with_replacement(range(16),4):
    counts = [sum((f&t).bit_count()%2 for t in tags) for f in range(1,16)]
    patterns.add((counts.count(0),
                  sum(1 << (i+1) for i,d in enumerate(counts) if d == 4),
                  sum(1 << (i+1) for i,d in enumerate(counts) if d == 3)))
literal = ','.join(f'({l},{a},{b})' for l,a,b in sorted(patterns))
base = base.replace('    count: i32,','    count: i32,\n    caps: [[i32;16];16],',1)
base = base.replace('        result.push(MajorSet {','''
        let mut caps = [[0;16];16];
        for &(loss, all, three) in &PATTERNS {
            let doubles = (all & !major).count_ones() as i32;
            let singles = (three & !major).count_ones() as i32;
            for u in 0..16 {
                let a = min(doubles,u as i32);
                caps[loss][u] = max(caps[loss][u], 2*a + min(singles,u as i32-a));
            }
        }
        result.push(MajorSet {
            caps,''')
base = base.replace('struct MajorSet {',
    f'const PATTERNS: [(usize,u16,u16);{len(patterns)}] = [{literal}];\n\nstruct MajorSet {{')
base = base[:base.index('                    let choices:')] + base[base.index('                    best = (0..best.len())'):]
base = base.replace('choices.iter().filter(|(loss,_)| *loss <= budget)\n                               .map(|(loss, caps)| best[budget - loss] + caps[u as usize])',
    '[0,1,3,7,15].into_iter().filter(|&loss| loss <= budget)\n                               .map(|loss| best[budget - loss] + major.caps[loss][u as usize])')
(work/'frontier_overlap.rs').write_text(base)
subprocess.run(['rustc','--edition=2021','-O',work/'frontier_overlap.rs','-o',work/'frontier_overlap'],check=True)
results = []
for group in json.loads((work/'frontier_rank.json').read_text()):
    current = json.loads(subprocess.check_output([work/'frontier_overlap',*map(str,group['group'])]))
    assert current['survivors'] <= group['after']
    results.append({**group,'excluding_major':current['survivors']})
(work/'frontier_overlap.json').write_text(json.dumps(results,indent=2)+'\n')
print(len(patterns), sum(x['after']-x['excluding_major'] for x in results),
      [x for x in results if x['after']!=x['excluding_major']])
