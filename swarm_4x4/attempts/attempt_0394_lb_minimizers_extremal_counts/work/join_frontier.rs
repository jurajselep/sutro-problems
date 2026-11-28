//! Enumerate the common inverse-functional and low-nullity necessary conditions.
use std::cmp::{max, min};
use std::env;
use std::time::Instant;

const INVERSE: [u32; 16] = [0, 1, 9, 14, 13, 11, 7, 6, 15, 2, 12, 5, 10, 4, 3, 8];

fn visible(f: u32, t: u32) -> bool {
    (f & t).count_ones() % 2 == 1
}
fn char_mask(test: impl Fn(u32) -> bool) -> u16 {
    (1..16).filter(|&f| test(f)).fold(0, |m, f| m | 1 << f)
}

struct MajorSet {
    count: i32,
    annihilator: i32,
    weighted_rank_demand: i32,
    weighted_leaf_cap: i32,
    weighted_pair_cap: i32,
}

fn major_sets(limit: i32) -> Vec<MajorSet> {
    let mut result = Vec::new();
    for bits in 0..=32767_u16 {
        let major = bits << 1;
        let h = major.count_ones() as i32;
        if h > limit {
            continue;
        }
        let good: Vec<u32> = (1..16)
            .filter(|&t| {
                (0..16).any(|l| {
                    char_mask(|f| visible(f, t) && !visible(l, INVERSE[f as usize])) & !major == 0
                })
            })
            .collect();
        let annihilator = char_mask(|f| good.iter().all(|&t| !visible(f, t)));
        // Choose characters that see exactly two eligible leaf tags. Any subset gives a valid cut.
        let cut = char_mask(|f| good.iter().filter(|&&t| visible(f, t)).count() == 2);
        let cut_hits =
            |t, u| (cut & char_mask(|f| visible(f, t) || visible(f, u))).count_ones() as i32;
        let leaf_cap = good.iter().map(|&t| cut_hits(t, 0)).max().unwrap_or(0);
        let mut pair_cap = 0;
        for t in 0..16 {
            for u in 0..16 {
                pair_cap = max(pair_cap, cut_hits(t, u));
            }
        }
        result.push(MajorSet {
            count: h,
            annihilator: annihilator.count_ones() as i32,
            weighted_rank_demand: 32 * cut.count_ones() as i32,
            weighted_leaf_cap: leaf_cap,
            weighted_pair_cap: pair_cap,
        });
    }
    result
}

// p product slots, d distinct endpoint vectors and at least c directions used four times.
fn check(
    p: i32,
    d: i32,
    c: i32,
    majors: &[MajorSet],
) -> (u64, u64, u64, Option<(i32, i32, i32, i32)>) {
    let gross = 4 * d + 8 * p - 480;
    let extras = 2 * p - d;
    let mut tested = 0;
    let mut survivors = 0;
    let mut first = None;
    let join_mode = env::var("JOIN_MODE").unwrap_or_default();
    let mut tallies = [0_u64; 4];
    let mut joint_profiles = std::collections::BTreeSet::new();
    let mut profiles = 0;
    // Degree k>=5 costs at least nine units of incidence ceiling (4+4k-15).
    // Count all high-degree profiles fitting the budget, then recover degrees one and two.
    fn recur(
        next: i32,
        budget: i32,
        used: i32,
        degrees: &mut Vec<i32>,
        visit: &mut impl FnMut(&[i32]),
    ) {
        visit(degrees);
        for k in next..=budget / 4 + 4 {
            let max_active = 16 - (1 << (4 - min(k, 4)));
            let penalty = 4 + 4 * k - max_active;
            if penalty > budget || k - 1 > used {
                break;
            }
            degrees.push(k);
            recur(k, budget - penalty, used - k + 1, degrees, visit);
            degrees.pop();
        }
    }
    if gross < 0 {
        return (0, 0, survivors, first);
    }
    recur(3, gross, extras, &mut Vec::new(), &mut |degrees| {
        let n4 = degrees.iter().filter(|&&k| k >= 4).count() as i32;
        if n4 < c {
            return;
        }
        let n2 = extras - degrees.iter().map(|k| k - 1).sum::<i32>();
        let nonleaves = n2 + degrees.len() as i32;
        let leaves = d - nonleaves;
        if n2 < 0 || leaves < 0 {
            return;
        }
        let defect: i32 = degrees
            .iter()
            .map(|&k| 4 + 4 * k - (16 - (1 << (4 - min(k, 4)))))
            .sum();
        let excess = gross - defect;
        profiles += 1;
        for major in majors {
            let h = major.count;
            for u in 0..=min(excess - 2 * h, 15 - h) {
                tested += 1;
                let spare = excess - 2 * h - u;

                let mut best = vec![0; spare as usize + 1];
                for &k in degrees {
                    if k != 4 {
                        for b in &mut best {
                            *b += (k - 2) * u;
                        }
                        continue;
                    }
                    let choices: [(usize, [i32; 16]); 5] = [(15,[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]),(7,[0,2,4,6,8,10,12,14,16,16,16,16,16,16,16,16]),(3,[0,2,4,6,8,9,10,11,12,12,12,12,12,12,12,12]),(1,[0,2,4,5,6,7,8,8,8,8,8,8,8,8,8,8]),(0,[0,2,3,4,5,6,6,6,6,6,6,6,6,6,6,6])];
                    best = (0..best.len()).map(|budget| {
                        choices.iter().filter(|(loss,_)| *loss <= budget)
                               .map(|(loss, caps)| best[budget - loss] + caps[u as usize])
                               .max().unwrap()
                    }).collect();
                }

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
                if u == 0
                    && degrees.is_empty()
                    && major.weighted_rank_demand
                        > leaves * major.weighted_leaf_cap + n2 * major.weighted_pair_cap
                {
                    continue;
                }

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
                survivors += 1;
                first.get_or_insert((h, u, leaves, nonleaves));
            }
        }
    });

    if join_mode == "report" {
        eprintln!("{},{},{},{}",tallies[0],tallies[1],tallies[2],tallies[3]);
        for (b,z,h,u) in joint_profiles {
            eprintln!("{b},{z},{h},{u}");
        }
    }
    (profiles, tested, survivors, first)
}

fn main() {
    let args: Vec<i32> = env::args()
        .skip(1)
        .map(|s| s.parse().expect("integer"))
        .collect();
    assert!(args.len() == 3 && args.iter().all(|&x| x >= 0), "use P D c");
    let begin = Instant::now();
    let (p, d, c) = (args[0], args[1], args[2]);
    let max_major = (4 * d + 8 * p - 5 * c - 480) / 2;
    let majors = major_sets(max_major);
    let (profiles, tested, survivors, first) = check(p, d, c, &majors);
    println!("{{\"P\":{},\"D\":{},\"c\":{},\"profiles\":{},\"configurations\":{},\"survivors\":{},\"first\":{},\"ms\":{:.2}}}",
        p,d,c,profiles,tested,survivors,
        first.map_or_else(||"null".to_string(),|(h,u,l,n)|format!("[{h},{u},{l},{n}]")),
        begin.elapsed().as_secs_f64()*1000.0);
}
