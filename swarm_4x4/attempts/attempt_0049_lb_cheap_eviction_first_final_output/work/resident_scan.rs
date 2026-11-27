//! Enumerate the projected integer relaxation from attempt 0038, or the admissible
//! labelled four-cycles. Rows are lexicographically ordered and contain no header.
//! Optional constraints are explained in the usage text. No external crates.
use std::env;
use std::io::{self, BufWriter, Write};
use std::process::ExitCode;

const USAGE: &str = "Usage: extremal-scan cycles
       extremal-scan cases CAP [--exact-tier-one] [--arrival] [--operand-charge] [--saturation]

cases columns: c P N4 M4 Q4 T0 Dmax. Q4 is the least feasible count at those
coordinates; other eliminated counts take their minimum feasible values.
--exact-tier-one  Add P+32 ≤ 2 Q1 from attempt 0033.
--arrival        Add the three extra tier-four cut inequalities from attempt 0035.
--operand-charge Add attempt 0041's two-branch operand arrival inequality.
--saturation     Apply attempt 0038's provisional saturation implication and
                 append an eighth column D for each surviving actual direction count.
cycles columns:  Four ordered nonzero 4-bit tags around a labelled cycle.
Results describe these finite relaxations. Universal scores require the Lean gate.";

#[derive(Default)]
struct Cuts {
    tier_one: bool,
    arrival: bool,
    saturation: bool,
    operand_charge: bool,
}

fn cases(out: &mut impl Write, cap: i64, cuts: &Cuts) -> io::Result<()> {
    // P ≤ floor((cap−168)/4) follows from T0 ≥ 3P+32 and the residual tiers.
    for c in 0..=32 {
        let n0 = 32 - c;
        let n1 = (31 - c).max(0);
        for p in 0..=(cap - 168).div_euclid(4) {
            let t_floor = n0 + (2 * p + 64).max(3 * p + 32);
            let q1 = if cuts.tier_one {
                32.max((p + 33) / 2)
            } else {
                32
            };
            let available = cap - n1 - p - q1 - 104;
            let operand_cover = (537 + 5 * c) / 2 - 2 * p; // T0+M4 must reach this.
            for n4 in (28 - c).max(0)..=available - t_floor.max(operand_cover) {
                for m4 in 0..=available - t_floor - n4 {
                    let cut_sum = 3 * n4 + m4;
                    let mut q4 = ((98 - cut_sum).div_euclid(4)).max(0);
                    let mut exit_extra = 0;
                    if cuts.arrival {
                        q4 = q4.max((95 - cut_sum).div_euclid(3)); // 93 ≤ cut_sum + 3Q4
                        while q4 <= 2 && cut_sum + q4 + 2 * (q4 - 1).max(0) < 96 {
                            q4 += 1;
                        }
                        // E4 ≥ 12 and E4 + Q4 ≥ 13. Q4 + E4 is nondecreasing in Q4.
                        exit_extra = (1 - q4).max(0);
                    }
                    let t_min = t_floor.max(operand_cover - m4);
                    for t0 in t_min..=available - n4 - m4 - q4 - exit_extra {
                        // N0 is projected away. The second branch is increasing in N0,
                        // whose greatest feasible value follows from both bounds on T0.
                        let n0_max = t0 - (2 * p + 64).max(3 * p + 32);
                        if cuts.operand_charge
                            && 2 * t0 + 2 * m4 + 4 * p < 538 + 5 * c
                            && 2 * n0_max + 2 * m4 + 8 * p < 408 + 5 * c
                        {
                            continue;
                        }
                        let d_max = (t0 + m4 - 2 * p - 28).div_euclid(2);
                        if cuts.saturation {
                            let d_min = (483 + 5 * c) / 4 - 2 * p;
                            for d in d_min..=d_max {
                                if d + 2 * p != 120 || p + d >= 84 {
                                    writeln!(out, "{c} {p} {n4} {m4} {q4} {t0} {d_max} {d}")?;
                                }
                            }
                        } else {
                            writeln!(out, "{c} {p} {n4} {m4} {q4} {t0} {d_max}")?;
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

fn cycles(out: &mut impl Write) -> io::Result<()> {
    let mut classified = 0;
    for a in 1..16u32 {
        for b in 1..16u32 {
            for c in 1..16u32 {
                for d in 1..16u32 {
                    if a == b || b == c || c == d || d == a {
                        continue;
                    }
                    let tags = [a, b, c, d];
                    let invalid = (1..16u32).any(|f| {
                        let bits = tags
                            .iter()
                            .enumerate()
                            .fold(0, |mask, (i, t)| mask | (((f & t).count_ones() % 2) << i));
                        matches!(bits, 3 | 6 | 9 | 12 | 15)
                    });
                    if !invalid {
                        assert!((a == c && d == a ^ b) || (b == d && c == a ^ b));
                        writeln!(out, "{a} {b} {c} {d}")?;
                        classified += 1;
                    }
                }
            }
        }
    }
    assert_eq!(classified, 420);
    Ok(())
}

fn run() -> Result<(), String> {
    let args: Vec<_> = env::args().skip(1).collect();
    let mut out = BufWriter::new(io::stdout().lock());
    match args.as_slice() {
        [cmd] if cmd == "--help" || cmd == "-h" => {
            println!("{USAGE}");
            return Ok(());
        }
        [cmd] if cmd == "cycles" => cycles(&mut out),
        [cmd, cap, flags @ ..] if cmd == "cases" => {
            let cap = cap
                .parse::<u32>()
                .map_err(|_| format!("Invalid cost cap: {cap}"))?;
            let mut cuts = Cuts::default();
            for flag in flags {
                match flag.as_str() {
                    "--arrival" => cuts.arrival = true,
                    "--exact-tier-one" => cuts.tier_one = true,
                    "--operand-charge" => cuts.operand_charge = true,
                    "--saturation" => cuts.saturation = true,
                    _ => return Err(format!("Unknown option: {flag}\n{USAGE}")),
                }
            }
            cases(&mut out, i64::from(cap), &cuts)
        }
        _ => return Err(USAGE.to_owned()),
    }
    .and_then(|_| out.flush())
    .map_err(|error| error.to_string())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(message) => {
            eprintln!("{message}");
            ExitCode::FAILURE
        }
    }
}
