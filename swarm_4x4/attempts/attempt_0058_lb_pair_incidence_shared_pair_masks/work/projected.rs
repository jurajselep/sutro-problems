//! Count rows of the finite extremal relaxation, summing whole T0 intervals.
use std::env;
use std::io::{self, BufRead, BufWriter, Write};
use std::process::ExitCode;

const HELP: &str = "Usage: extremal-scan count CAP [FLAGS...]
       extremal-scan batch < queries.txt
Each nonempty input line is CAP followed by any of --exact-tier-one, --arrival,
--operand-charge, --joint-tiers, --copy-charge and --saturation. One projected row count is printed per query,
in order. Saturation applies the provisional condition from attempt 0038.
--joint-tiers applies the proved nine-cell operand cover, the four- and nine-cell
mixing costs, and the remaining nine-cell read budget from attempts 0043 and 0045.
--copy-charge includes --joint-tiers and applies attempt 0051's charge for clean
basis directions and COPY reads at both tiers. Counts describe a relaxation.
To screen additional hypotheses, add --min-products=N or --min-q4=N. The latter
raises the minimum four-cell quadratic read count before computing exit cost.";

#[derive(Default)]
struct Cuts {
    exact_tier_one: bool,
    arrival: bool,
    operand_charge: bool,
    joint_tiers: bool,
    copy_charge: bool,
    saturation: bool,
    min_products: i64,
    min_q4: i64,
}

fn query<'a>(mut words: impl Iterator<Item = &'a str>) -> Result<(i64, Cuts), String> {
    let cap = words.next().ok_or("Missing cost cap")?;
    let cap = cap
        .parse::<u32>()
        .map_err(|_| format!("Invalid cost cap: {cap}"))?;
    let mut cuts = Cuts::default();
    for word in words {
        match word {
            "--exact-tier-one" => cuts.exact_tier_one = true,
            "--arrival" => cuts.arrival = true,
            "--operand-charge" => cuts.operand_charge = true,
            "--joint-tiers" => cuts.joint_tiers = true,
            "--copy-charge" => {
                cuts.copy_charge = true;
                cuts.joint_tiers = true;
            }
            "--saturation" => cuts.saturation = true,
            word if word.starts_with("--min-products=") || word.starts_with("--min-q4=") => {
                let (name, number) = word.split_once('=').unwrap();
                let floor = number
                    .parse::<u32>()
                    .map(i64::from)
                    .map_err(|_| format!("Invalid floor: {word}"))?;
                if name == "--min-products" {
                    cuts.min_products = cuts.min_products.max(floor);
                } else {
                    cuts.min_q4 = cuts.min_q4.max(floor);
                }
            }
            _ => return Err(format!("Unknown flag: {word}")),
        }
    }
    Ok((i64::from(cap), cuts))
}

// The successive numbers of admissible directions above D_min are 1,1,2,2,...
fn direction_prefix(len: i64) -> u128 {
    let n = len as u128;
    ((n + 1) / 2) * ((n + 2) / 2)
}

fn saturated_interval(lo: i64, hi: i64, d_min: i64, m4: i64, p: i64) -> u128 {
    // D ≤ floor((T0 + M4 - 2P - 28)/2).
    let first = 2 * d_min - m4 + 2 * p + 28;
    let start = lo.max(first);
    if start > hi {
        return 0;
    }
    let mut count = direction_prefix(hi - first + 1) - direction_prefix(start - first);
    let excluded = 120 - 2 * p;
    if excluded >= d_min && p + excluded < 84 {
        let first_excluded = start.max(2 * excluded - m4 + 2 * p + 28);
        count -= (hi - first_excluded + 1).max(0) as u128;
    }
    count
}

fn count(cap: i64, cuts: &Cuts) -> Result<u128, String> {
    let mut total = 0u128;
    for c in 0..=32 {
        let n0 = 32 - c;
        let n1 = (31 - c).max(0);
        let n4_min = (28 - c).max(0);
        // Even at the cheapest N4 and Q1, the budget must pay for both
        // T0+M4 >= cover and T0 >= N0+max(2P+64, 3P+32).
        let min_quadratic_cost = cuts.min_q4.max(i64::from(cuts.arrival));
        let remaining = cap - n1 - n4_min - 32 - 104 - min_quadratic_cost;
        let min_p = cuts.min_products.max((537 + 5 * c) / 2 - remaining);
        let max_p = (remaining - n0 - 64)
            .div_euclid(3)
            .min((remaining - n0 - 32).div_euclid(4));
        for p in min_p..=max_p {
            let product_reads = (2 * p + 64).max(3 * p + 32);
            let t_floor = n0 + product_reads;
            let q1 = if cuts.exact_tier_one {
                32.max((p + 33) / 2)
            } else {
                32
            };
            let available = cap - n1 - p - q1 - 104;

            // Both branches of the operand charge impose a lower bound on T0+M4.
            let mut cover = (537 + 5 * c) / 2 - 2 * p;
            if cuts.operand_charge {
                let first = (539 + 5 * c) / 2 - 2 * p;
                let second = (409 + 5 * c) / 2 + product_reads - 4 * p;
                cover = cover.max(first.min(second));
            }
            // OperandMixing.reads S and ≥32 creations imply T0 + M_S ≥ 200 − S.
            // CheapForms.cheap_reads_exact 9 supplies the other two bounds.
            let mut cover9 = 0;
            if cuts.joint_tiers {
                let nine_plain = (527 + 5 * c) / 2 - 2 * p;
                let nine_strict = (529 + 5 * c) / 2 - 2 * p;
                let nine_charged = (399 + 5 * c) / 2 + product_reads - 4 * p;
                // Attempt 0051 strengthens T0 + M_S + S to ≥ ceil((368+P)/2).
                let mixing = if cuts.copy_charge {
                    200.max(184 + (p + 1) / 2)
                } else {
                    200
                };
                cover9 = (mixing - 9).max(nine_plain).max(nine_strict.min(nine_charged));
                // M9 ≤ M4, so T0 + M4 must pay for both covers.
                cover = cover.max(mixing - 4).max(cover9);
            }
            let n4_max = available - t_floor.max(cover) - min_quadratic_cost;
            let d_min = (483 + 5 * c) / 4 - 2 * p;
            for n4 in n4_min..=n4_max {
                let budget = available - n4;
                // Q4 cannot exceed this even when T0+M4 pays only its floor.
                let q4_max = budget - t_floor.max(cover);
                let mut m4_min = 0.max(95 - 3 * n4 - 4 * q4_max);
                if cuts.arrival {
                    m4_min = m4_min.max(93 - 3 * n4 - 3 * q4_max);
                    if q4_max <= 2 {
                        m4_min = m4_min.max(96 - 3 * n4 - 2 * q4_max);
                    }
                }
                for m4 in m4_min..=budget - t_floor - min_quadratic_cost {
                    let cut_sum = 3 * n4 + m4;
                    let mut q4 = cuts.min_q4.max((98 - cut_sum).div_euclid(4));
                    let mut exit_extra = 0;
                    if cuts.arrival {
                        q4 = q4.max((95 - cut_sum).div_euclid(3));
                        // Either Q4 ≥ 3 or 2Q4 ≥ 96 - cut_sum.
                        q4 = q4.max(3.min((97 - cut_sum).div_euclid(2)));
                        exit_extra = (1 - q4).max(0);
                    }
                    let lo = t_floor.max(cover - m4);
                    let mut hi = budget - m4 - q4 - exit_extra;
                    if cuts.joint_tiers {
                        // hi reserves R9=34 and E4=12+exit_extra. With flexible
                        // R9, the largest T0+M9 after funding N9 and E9 is:
                        let nine_pool = hi + 34 - (23 - c).max(0) - 7;
                        if nine_pool < cover9 {
                            continue;
                        }
                        // M9 is nonnegative and can take any value through M4.
                        hi = hi.min(nine_pool);
                    }
                    if hi < lo {
                        continue;
                    }
                    for t in lo..=hi {
                        let d_max = (t + m4 - 2 * p - 28).div_euclid(2);
                        let ds: Vec<_> = (d_min..=d_max).filter(|&d| !cuts.saturation ||
                            d + 2*p != 120 || p+d >= 84).collect();
                        println!("{c} {p} {n4} {m4} {q4} {t} {d_min} {d_max} {ds:?}");
                    }
                    let rows = if cuts.saturation {
                        saturated_interval(lo, hi, d_min, m4, p)
                    } else {
                        (hi - lo + 1) as u128
                    };
                    total = total.checked_add(rows).ok_or("Row count exceeds u128")?;
                }
            }
        }
    }
    Ok(total)
}

fn run() -> Result<(), String> {
    let args: Vec<_> = env::args().skip(1).collect();
    match args.as_slice() {
        [cmd, flag] if (cmd == "batch" || cmd == "count") && (flag == "--help" || flag == "-h") => {
            println!("{HELP}");
        }
        [cmd, words @ ..] if cmd == "count" => {
            let (cap, cuts) = query(words.iter().map(String::as_str))?;
            println!("{}", count(cap, &cuts)?);
        }
        [cmd] if cmd == "batch" => {
            let mut out = BufWriter::new(io::stdout().lock());
            for (i, line) in io::stdin().lock().lines().enumerate() {
                let line = line.map_err(|e| e.to_string())?;
                if line.trim().is_empty() {
                    continue;
                }
                let (cap, cuts) =
                    query(line.split_whitespace()).map_err(|e| format!("Line {}: {e}", i + 1))?;
                writeln!(out, "{}", count(cap, &cuts)?)
                    .and_then(|_| out.flush())
                    .map_err(|e| e.to_string())?;
            }
        }
        _ => return Err(HELP.to_owned()),
    }
    Ok(())
}

fn main() -> ExitCode {
    match run() {
        Ok(()) => ExitCode::SUCCESS,
        Err(err) => {
            eprintln!("{err}");
            ExitCode::FAILURE
        }
    }
}
