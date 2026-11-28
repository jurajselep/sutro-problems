"""Test shared rank slack and twin failure capacity on archived cap-448 rows."""
from collections import Counter
import json
import os
import re
from pathlib import Path
import subprocess

WORK = Path(__file__).resolve().parent
ATTEMPTS = WORK.parents[1]

def peer(attempt, filename):
    return next(ATTEMPTS.glob(f"attempt_{attempt:04d}_*")) / filename

# Retain the earlier inverse-functional and degree-profile screens as controls.
source = peer(249, "work/frontier_joint.rs").read_text()
source = source.replace("    let mut first = None;", """    let mut first = None;
    let join_mode = env::var("JOIN_MODE").unwrap_or_default();
    let mut tallies = [0_u64; 4];
    let mut joint_profiles = std::collections::BTreeSet::new();""")
source = source.replace("                survivors += 1;", """
                tallies[0] += 1;
                // A physical leaf with no possible major-only inverse pairing
                // must attach to a nonleaf. Count unordered same-root pairs.
                let mut checks = [false; 3];
                for z in 0..=min(leaves,spare/8) {
                    let needed = max((leaves-z)*max(2-h,0), annihilator_needed);
                    let attach = if h < 2 {leaves-z} else {annihilator_needed};
                    let physical_pairs = max(0, attach-nonleaves);
                    let old_forced = max(0,4-h)*physical_pairs;
                    let residual = spare-8*z;
                    let old_ok = old_forced <= u &&
                        needed <= 2*u-old_forced+best[residual as usize];
                    checks[0] |= old_ok;

                    // In a major character k independent twin pivots require
                    // k units above rank 32. Across the majors their combined
                    // nullity is at most 2*h+residual. Concentrating all excess
                    // at one major maximizes the unordered pair allowance.
                    let major_capacity = if h == 0 {0} else {
                        (h-1)*3 + (3+residual)*(2+residual)/2
                    };
                    let forced = max(old_forced, 4*physical_pairs-major_capacity);
                    checks[1] |= old_ok && forced <= u;
                    // A marked near character contributes one failed leaf and
                    // no branch charge. Nonmarked stars share the same smaller
                    // character list. For each degree >= 3, removing m chars
                    // cannot increase its previous cap and permits at most
                    // (degree-2)*(u-m) branch units.
                    if old_ok && forced <= u {
                        let marked = forced;
                        let branch: i32 = degrees.iter().map(|k| k-2).sum();
                        let joined = needed <= 2*u-marked +
                            min(best[residual as usize],branch*(u-marked));
                        if joined {
                            joint_profiles.insert((branch,z,h,u));
                        }
                        checks[2] |= joined;
                    }
                }
                for (i, ok) in checks.into_iter().enumerate() {
                    tallies[i+1] += u64::from(ok);
                }
                survivors += 1;""")
source = source.replace("    (profiles, tested, survivors, first)\n}", """
    if join_mode == "report" {
        eprintln!("{},{},{},{}",tallies[0],tallies[1],tallies[2],tallies[3]);
        for (b,z,h,u) in joint_profiles {
            eprintln!("{b},{z},{h},{u}");
        }
    }
    (profiles, tested, survivors, first)
}""")
path = WORK / "join_frontier.rs"
path.write_text(source)
binary = WORK / "join_frontier"
subprocess.run(["rustc", "--edition=2021", "-O", path, "-o", binary], check=True)
rows = Counter()
row_data = []
for line in peer(237, "work/frontier448.txt").read_text().splitlines():
    head, body = line.split("|")
    index, directions, *_ = map(int, head.split())
    counters = tuple(map(int, body.split()))
    key = counters[7], directions, counters[0]
    rows[key] += 1
    row_data.append((index, key, counters))

surviving_profiles = {}
retained = [0] * 4
for (products, directions, frequent), multiplicity in sorted(rows.items()):
    proc = subprocess.run(
        [binary, str(products), str(directions), str(frequent)], text=True,
        capture_output=True, check=True, env={**os.environ, "JOIN_MODE": "report"},
    )
    summary, *profiles = proc.stderr.strip().splitlines()
    tallies = list(map(int, summary.split(",")))
    surviving_profiles[products, directions, frequent] = {
        tuple(map(int, profile.split(","))) for profile in profiles
    }
    baseline = json.loads(proc.stdout)
    assert tallies[0] == baseline["survivors"]
    for i, n in enumerate(tallies):
        retained[i] += multiplicity * bool(n)
    print(products, directions, frequent, multiplicity, *tallies, flush=True)

print("retained rows: control, peer twins, + shared nullity, + reduced branch", retained)


# Intersect the exact same coarse graph profile with the later cap-448
# classification, endpoint parity and Hall constraints from attempt 0380.
from z3 import Implies, Ints, Or, Solver, sat, unsat

profile_source = peer(203, "candidate/lean/Matmul4x4/Proofs/Cap448Profiles.lean").read_text()
profile_body = profile_source.split("def possibilities : List Profile := [")[1].split("]")[0]
lean_profiles = [tuple(map(int, match)) for match in re.findall(
    r"\((\d+),(\d+),(\d+),(\d+),(\d+),(\d+),(\d+)\)", profile_body)]
assert len(lean_profiles) == 45

hall_rows = []
hall_pairs = 0
for index, key, counters in row_data:
    p, d, c = key
    _, n0, _, _, m4, _, _, _, _, _, r9, _, _, cancels = counters
    common = {profile[3:] for profile in lean_profiles
              if profile[:3] == (p,c,d) and (p,c,d,profile[5]) != (40,2,44,0)}
    common &= surviving_profiles[key]
    clean, mixed, m9 = Ints("clean mixed m9")
    solver = Solver()
    solver.add(clean >= 0, mixed >= 0, m9 >= 0, m9 <= m4, 31+m9 <= c+r9)
    solver.add(480+5*clean <= 4*d+8*p)
    solver.add(Implies(Or(p <= 38, 4*p < 152+3*clean+(clean+3)/4),
                       485+5*clean <= 4*d+8*p))
    for supply in (4+m4+n0, 9+m9+n0):
        solver.add(32+2*d+mixed <= clean+2*(supply+cancels))
        solver.add(Implies(mixed == 0, 32+2*d <= clean+2*supply))
    status = solver.check()
    assert status in (sat, unsat)
    if common and status == sat:
        hall_rows.append((index,key))
        hall_pairs += len(common)
print("with Hall, parity, and a shared profile:", hall_rows, "pairs:", hall_pairs)
print("if the extension-field path/cycle inputs for (37,48) hold:",
      [index for index, (p,d,c) in hall_rows if (p,d) != (37,48)])
