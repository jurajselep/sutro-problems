"""Replay the attempt-165 obstruction with jointly paid rank-loss branch caps."""
import json
from pathlib import Path
import subprocess

work = Path(__file__).resolve().parent
project = work.parents[2]
source = next(project.glob('attempts/attempt_0165*/work/frontier.rs')).read_text()
profiles = json.loads((work / 'profiles.json').read_text())['caps_by_exact_visibility_loss']
table = ','.join(f'({loss},[{",".join(map(str, values))}])' for loss, values in profiles.items())
start = source.index('                let mut possible = 2 * u;')
end = source.index('                let mut needed', start)
replacement = '''
                let mut best = vec![0; spare as usize + 1];
                for &k in degrees {
                    if k != 4 {
                        for b in &mut best {
                            *b += (k - 2) * u;
                        }
                        continue;
                    }
                    let choices: [(usize, [i32; 16]); 5] = [TABLE];
                    best = (0..best.len()).map(|budget| {
                        choices.iter().filter(|(loss,_)| *loss <= budget)
                               .map(|(loss, caps)| best[budget - loss] + caps[u as usize])
                               .max().unwrap()
                    }).collect();
                }
                let possible = 2*u + best[spare as usize];
'''.replace('TABLE', table)
(work/'frontier_rank.rs').write_text(source[:start]+replacement+source[end:])
subprocess.run(['rustc','-O',work/'frontier_rank.rs','-o',work/'frontier_rank'],check=True)
old = next(project.glob('attempts/attempt_0165*/work/frontier'))
frontier = json.loads(next(project.glob('attempts/attempt_0219*/work/frontier.json')).read_text())
groups = {(g['products'],d,g['frequent']) for cap in frontier['caps'][:2]
          for g in cap['groups'] for d in g['surviving_directions']}
results = []
for group in sorted(groups):
    args = list(map(str, group))
    before = json.loads(subprocess.check_output([old,*args]))
    after = json.loads(subprocess.check_output([work/'frontier_rank',*args]))
    assert after['survivors'] <= before['survivors']
    results.append({'group':group,'before':before['survivors'],'after':after['survivors']})
(work/'frontier_rank.json').write_text(json.dumps(results,indent=2)+'\n')
print(results)

joint = (work/'frontier_rank.rs').read_text()
joint = joint.replace('                let nonzero_leaves = leaves - spare / 8; // a zero-tag leaf consumes eight incidences\n','')
begin = joint.index('                let possible = 2*u + best[spare as usize];')
end = joint.index('                if u == 0',begin)
joint = joint[:begin] + '''
                let a = major.annihilator;
                let mut annihilator_needed = 0;
                if a > 0 && nonleaves < 32 {
                    let hits = (a + 1) / 2;
                    annihilator_needed = (a * (32 - nonleaves) + hits - 1) / hits;
                }
                if !(0..=min(leaves,spare/8)).any(|zero_leaves| {
                    let needed = max((leaves-zero_leaves)*max(2-h,0), annihilator_needed);
                    needed <= 2*u + best[(spare-8*zero_leaves) as usize]
                }) {
                    continue;
                }
''' + joint[end:]
(work/'frontier_joint.rs').write_text(joint)
subprocess.run(['rustc','-O',work/'frontier_joint.rs','-o',work/'frontier_joint'],check=True)
for entry in results:
    args = list(map(str,entry['group']))
    entry['joint'] = json.loads(subprocess.check_output([work/'frontier_joint',*args]))['survivors']
    assert entry['joint'] <= entry['after']
(work/'frontier_joint.json').write_text(json.dumps(results,indent=2)+'\n')
print('Additional exclusions from joint zero-leaf charge:',
      sum(x['after'] - x['joint'] for x in results))
