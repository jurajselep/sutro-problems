"""Apply a necessary shared-neighbor test to the cap-448 count projection."""
import glob
import json
from pathlib import Path
import subprocess

work = Path(__file__).resolve().parent
source_path = glob.glob(str(work.parents[1] / 'attempt_0249*/work/frontier_joint.rs'))[0]
source = Path(source_path).read_text()
source = source.replace('    let mut first = None;', '    let mut first = None;\n    let mut rejected = 0;')
source = source.replace('                survivors += 1;', '''                if h < 4 && !(0..=min(leaves,spare/8)).any(|zero_leaves| {
                    let nonzero = leaves-zero_leaves;
                    let needed = max(nonzero*(2-h), annihilator_needed);
                    let separate = if h < 2 {nonzero} else {annihilator_needed};
                    let forced_twins = max(0, separate-nonleaves)*(4-h);
                    forced_twins <= u &&
                        needed <= 2*u-forced_twins+best[(spare-8*zero_leaves) as usize]
                }) {
                    rejected += 1;
                }
                survivors += 1;''')
source = source.replace('    (profiles, tested, survivors, first)',
                        '    eprintln!("{}", rejected);\n    (profiles, tested, survivors, first)')
path = work/'frontier_twins.rs'
path.write_text(source)
binary = work/'frontier_twins'
subprocess.run(['rustc','--edition=2021','-O',path,'-o',binary],check=True)
frontier = json.loads(Path(glob.glob(str(work.parents[1]/'attempt_0219*/work/frontier.json'))[0]).read_text())
results = []
for g in frontier['caps'][0]['groups']:
    for d in g['surviving_directions']:
        triple = [g['products'],d,g['frequent']]
        check = subprocess.run([binary,*map(str,triple)],capture_output=True,text=True,check=True)
        baseline = json.loads(check.stdout)['survivors']
        lost = int(check.stderr)
        results.append(dict(group=triple, baseline=baseline, excluded=lost, surviving=baseline-lost))
print(json.dumps(results,indent=2))
