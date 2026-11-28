"""Existentially choose one common near mask and charge rank loss on it."""
import json
from pathlib import Path
import subprocess
from near_masks import spectrum

work = Path(__file__).resolve().parent
prior = next(work.parents[1].glob('attempt_0249*/work'))
source = (prior / 'frontier_joint.rs').read_text()
patterns = [(loss, a << 1, b << 1) for loss, group in spectrum().items() for a, b in sorted(group)]
rows = ','.join(f'({loss},{a},{b})' for loss,a,b in patterns)
code = f"const PATTERNS: &[(usize,u16,u16)] = &[{rows}];\n"
code += """
struct MaskData {
    caps: Vec<[i32; 5]>,
    eligible_visibility: Vec<u16>,
}

impl MaskData {
    fn new() -> Self {
        let mut caps = vec![[0;5]; 32768];
        let losses = [0,1,3,7,15];
        for &(loss, four, three) in PATTERNS {
            let i = losses.iter().position(|&l| l == loss).unwrap();
            let mut near = 0;
            loop {
                let cap = 2 * (four & near).count_ones() + (three & near).count_ones();
                caps[(near >> 1) as usize][i] = max(caps[(near >> 1) as usize][i], cap as i32);
                if near == 65534 { break }
                near += 2;
            }
        }

        let failures = (1..16).map(|t| {
            (0..16).map(|l| char_mask(|f| visible(f,t) && !visible(l,INVERSE[f as usize])))
                .collect::<Vec<_>>()
        }).collect::<Vec<_>>();
        let mut eligible_visibility = vec![0;32768];
        for mask in 0..32768 {
            for (t, ways) in failures.iter().enumerate() {
                if ways.iter().any(|&w| w & !((mask as u16) << 1) == 0) {
                    eligible_visibility[mask] |= char_mask(|f| visible(f,t as u32+1));
                }
            }
        }
        Self { caps, eligible_visibility }
    }

    fn test(&self, major: u16, u: i32, spare: i32, n4: i32, other: i32,
            leaves: i32, nonleaves: i32, floor: i32, h: i32, use_visibility: bool) -> bool {
        let available = 65534 ^ major;
        let losses = [0,1,3,7,15];
        let mut near = available;
        loop {
            if near.count_ones() == u as u32 &&
                (!use_visibility || nonleaves >= 32 ||
                 self.eligible_visibility[((major | near) >> 1) as usize] == 65534)
            {
                let cap = self.caps[(near >> 1) as usize];
                let mut best = vec![0; spare as usize + 1];
                for _ in 0..n4 {
                    best = (0..best.len()).map(|s| (0..5)
                        .filter(|&i| losses[i] <= s)
                        .map(|i| best[s-losses[i]] + cap[i]).max().unwrap()).collect();
                }
                if (0..=min(leaves, spare/8)).any(|zero| {
                    let needed = max((leaves-zero)*max(2-h,0), floor);
                    needed <= 2*u + other*u + best[(spare-8*zero) as usize]
                }) {
                    return true
                }
            }
            if near == 0 { return false }
            near = (near-1) & available;
        }
    }
}
"""
source = source.replace('struct MajorSet {', code + '\nstruct MajorSet {\n    mask: u16,')
source = source.replace('result.push(MajorSet {', 'result.push(MajorSet {\n            mask: major,')
source = source.replace('    let mut profiles = 0;',
'''    let mut profiles = 0;
    let data = MaskData::new();
    let mut geometry_pass = 0;
    let mut visibility_pass = 0;''')
source = source.replace('                survivors += 1;', '''
                let four = degrees.iter().filter(|&&k| k == 4).count() as i32;
                let other = degrees.iter().filter(|&&k| k != 4).map(|&k| k-2).sum::<i32>();
                if data.test(major.mask, u, spare, four, other, leaves, nonleaves,
                    annihilator_needed, h, false) {
                    geometry_pass += 1;
                    if data.test(major.mask, u, spare, four, other, leaves, nonleaves,
                        annihilator_needed, h, true) {
                        visibility_pass += 1;
                    }
                }
                survivors += 1;''')
source = source.replace('    (profiles, tested, survivors, first)',
'''    eprintln!("{} {}", geometry_pass, visibility_pass);
    (profiles, tested, survivors, first)''')
(work/'frontier_mask.rs').write_text(source)
subprocess.run(['rustc','--edition=2021','-O',work/'frontier_mask.rs','-o',work/'frontier_mask'],check=True)
results = []
for entry in json.loads((prior / 'frontier_joint.json').read_text()):
    result = subprocess.run([work/'frontier_mask', *map(str,entry['group'])],
                            capture_output=True, text=True, check=True, timeout=45)
    old = json.loads(result.stdout)['survivors']
    geometry, visibility = map(int, result.stderr.split())
    assert visibility <= geometry <= old == entry['joint']
    entry = {**entry, 'common_mask':geometry, 'visible_leaves':visibility}
    results.append(entry)
    print(entry, flush=True)
    (work/'frontier_mask.json').write_text(json.dumps(results,indent=2)+'\n')
