// Enumerate the joint read-counter relaxation proposed in attempt 80.
// Inputs are nonnegative integer counters with a common score cap.
// Y = T0 + M4 and Z = N0 + M4 remove a repeated pair of dependencies.
use std::env;
use std::io::{self, BufWriter, Write};

type Num = i64;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Frontier {
    JointReserve,
    HallCover,
    TwoFinal,
    RankLoss,
    RoundedCovers,
    StrictIncidence,
    FrequentSurplus,
    SmallProductVisibility,
}

fn finalization_floor(q4: Num) -> Num {
    match q4 {
        0 => 43,
        1 => 42,
        2 => 39,
        _ => 0,
    }
}

fn ceil_div(x: Num, k: Num) -> Num {
    -(-x).div_euclid(k)
}

fn cover_floor(frequent: Num, products: Num, frontier: Frontier) -> Num {
    let quarters = ceil_div(frequent, 4);
    let rounded = 120 + frequent + quarters;
    // At equality D + 2P = 120, D > P exactly when P < 40.
    let strict = if frontier >= Frontier::StrictIncidence && products < 40 {
        rounded.max(121)
    } else {
        rounded
    };
    let threshold = 4 * products < 152 + 3 * frequent + quarters;
    let small_products = frontier >= Frontier::SmallProductVisibility && products <= 38;
    if frontier >= Frontier::FrequentSurplus && (threshold || small_products) {
        // #171 additionally proves visibility when there are at most 38 products.
        strict.max(122 + frequent + frequent / 4)
    } else {
        strict
    }
}

// R16, R25, R9 and E4 distribute the final slack. In count mode
// stars and bars sums these choices without visiting each output row.
fn scan(
    cap: Num,
    frontier: Frontier,
    mut emit: Option<&mut dyn FnMut([Num; 14])>,
) -> Result<u128, String> {
    let mut count: u128 = 0;
    // The remaining fixed cost is 31 + E4_min + R9_min + R16_min.
    // The previous cut at 25 charges eight reads. Rank loss raises it to ten.
    let r25_min = if frontier >= Frontier::RankLoss {
        10
    } else {
        8
    };
    let free = cap - 97 - r25_min;
    for c in 0..=cap {
        let n0_min = (32 - c).max(0);
        let n1_min = (31 - c).max(0);
        let n4_min = (28 - c).max(0);
        for p in 0..=free - 196 {
            let incidence = cover_floor(c, p, frontier);
            let q1_base = ceil_div(p + 32, 2);
            let y_budget = free - p - q1_base - n1_min - n4_min;
            let mut y_min = 196
                .max(ceil_div(536 + 5 * c - 4 * p, 2))
                .max(n0_min + (2 * p + 64).max(3 * p + 32));
            // The four-cell creation reserve bounds Y = T0 + M4.
            let creation_y = 28 + 2 * incidence - 2 * p;
            if frontier >= Frontier::RoundedCovers {
                y_min = y_min.max(creation_y);
            }
            for y in y_min..=y_budget {
                let slack = y_budget - y;
                // D spends one additional Q1 and one unit of the T0 reserve.
                let d_max = slack.min(y - n0_min - 3 * p - 32);
                for d in 0..=d_max {
                    let q1_min = q1_base + d;
                    // Attempt 122: the six covers share this residual incidence.
                    let cover_need = incidence - 2 * p - d;
                    // The lower cover on Z uses the 538/408 disjunction.
                    let mut z_min = n0_min
                        .max(ceil_div(656 + 3 * c - 2 * y - 4 * p, 2))
                        .max(ceil_div(816 + 10 * c - 16 * p - 8 * d, 4));
                    // Attempt 82 charges distinct operand arrivals to distinct source
                    // reads: 264 <= 2*(N0 + M4 + D) + 4*P, with Z = N0 + M4.
                    if frontier >= Frontier::HallCover {
                        z_min = z_min.max(132 - d - 2 * p);
                    }
                    if frontier >= Frontier::RoundedCovers {
                        // The four-cell combined, Hall and copy-charge bounds on Z.
                        z_min = z_min
                            .max(2 * cover_need - 36)
                            .max(ceil_div(24 + 2 * cover_need - c, 2))
                            .max(88 + 2 * incidence - c - y - 2 * p);
                        if y == creation_y {
                            z_min = z_min.max(2 * incidence - 36 - 4 * p);
                        }
                    }
                    if 2 * y + 4 * p < 538 + 5 * c {
                        z_min = z_min.max(ceil_div(408 + 5 * c - 8 * p, 2));
                    }
                    let z_max = y - (2 * p + 64).max(3 * p + 32 + d);
                    if z_min > z_max {
                        continue;
                    }
                    let n1_budget = free - y - p - q1_min - n4_min;
                    let m4_need = ceil_div(528 + 5 * c - 6 * p, 4);
                    let r9_sum = ceil_div(568 + c - 8 * p, 4) - d;
                    let r9_term =
                        ceil_div(590 + 3 * c - 4 * p, 2).min(ceil_div(524 + 3 * c - 2 * p, 2)) - y;
                    for n1 in n1_min..=n1_budget {
                        let r9_min = 34.max(r9_sum - n1);
                        let q1_budget = free - y - p - n1 - n4_min - (r9_min - 34);
                        for q1 in q1_min..=q1_budget {
                            let slack4 = free - y - p - n1 - q1 - (r9_min - 34);
                            let mut m4_min = 0.max(m4_need - n1 - q1);
                            if frontier >= Frontier::RoundedCovers {
                                // Paired cover at four cells.
                                m4_min = m4_min.max(cover_need - 4 - n1);
                            }
                            let m4_max = (z_max - n0_min).min(r9_min + slack4 - n4_min - r9_term);
                            for m4 in m4_min..=m4_max {
                                let r9_base = r9_min.max(r9_term + m4);
                                let allowance = slack4 - (r9_base - r9_min);
                                // For any feasible Q4, 3*(N4+Q4)+M4 >= 93.
                                if 3 * allowance + m4 < 93 {
                                    continue;
                                }
                                let z_budget_min = ceil_div(
                                    760 - 2 * y + 4 * m4
                                        - 4 * (r9_base + allowance - n4_min)
                                        - c
                                        - 4 * p,
                                    2,
                                );
                                let z_start = z_min.max(n0_min + m4).max(z_budget_min);
                                for z in z_start..=z_max {
                                    let mut r9_lo = r9_base
                                        .max(ceil_div(760 - 2 * y - 2 * z + 4 * m4 - c - 4 * p, 4));
                                    if frontier >= Frontier::TwoFinal {
                                        // Hall at nine cells uses N0 = Z - M4.
                                        r9_lo = r9_lo.max(158 - c - (z - m4) - d - 2 * p);
                                    }
                                    if frontier >= Frontier::RoundedCovers {
                                        // All nine-cell covers bound R9. At the creation
                                        // floor itself, the disjunction requires the cover.
                                        let n0 = z - m4;
                                        let t0 = y - m4;
                                        let creation_floor = 54 + 2 * incidence - t0 - c - 2 * p;
                                        let cover_floor = 2 * incidence - n0 - c - 10 - 4 * p;
                                        r9_lo = r9_lo
                                            .max(2 * cover_need - n0 - c - 10)
                                            .max(cover_need - c - n1 + 22)
                                            .max(ceil_div(76 + 2 * cover_need - 3 * c, 2) - n0)
                                            .max(ceil_div(
                                                140 + 2 * incidence - 3 * c - t0 - n0 - 2 * p,
                                                2,
                                            ))
                                            .max(creation_floor)
                                            .max((creation_floor + 1).min(cover_floor));
                                    }
                                    let n4_budget = allowance - (r9_lo - r9_base);
                                    for n4 in n4_min..=n4_budget {
                                        let arrival = 3 * n4 + m4;
                                        let q4_min = 0.max(ceil_div(93 - arrival, 3));
                                        for q4 in q4_min..=n4_budget - n4 {
                                            if (q4 <= 2 && arrival + 2 * q4 < 96)
                                                || (q4 <= 1 && arrival + q4 < 96)
                                            {
                                                continue;
                                            }
                                            if frontier >= Frontier::TwoFinal
                                                && n4 + m4 < finalization_floor(q4)
                                            {
                                                continue;
                                            }
                                            let e4_min = 12.max(13 - q4);
                                            let spare = n4_budget - n4 - q4 - (e4_min - 12);
                                            if spare < 0 {
                                                continue;
                                            }
                                            let s = spare as u128;
                                            let combinations =
                                                (s + 1) * (s + 2) * (s + 3) * (s + 4) / 24;
                                            count = count
                                                .checked_add(combinations)
                                                .ok_or("row count exceeds u128")?;
                                            let Some(write_row) = emit.as_mut() else {
                                                continue;
                                            };
                                            for e in 0..=spare {
                                                for r in 0..=spare - e {
                                                    for s in 0..=spare - e - r {
                                                        for t in 0..=spare - e - r - s {
                                                            write_row([
                                                                c,
                                                                z - m4,
                                                                n1,
                                                                n4,
                                                                m4,
                                                                q4,
                                                                y - m4,
                                                                p,
                                                                q1,
                                                                e4_min + e,
                                                                r9_lo + r,
                                                                20 + s,
                                                                r25_min + t,
                                                                d,
                                                            ]);
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    Ok(count)
}

fn run() -> Result<(), String> {
    const USAGE: &str =
        "usage: joint-reserve {count|cases} CAP [--hall-cover|--two-final|--rank-loss|--rounded-covers|--strict-incidence|--frequent-surplus|--small-product-visibility]";
    let args: Vec<_> = env::args().skip(1).collect();
    if let [name, flag] = args.as_slice() {
        if name == "joint-reserve" && matches!(flag.as_str(), "-h" | "--help") {
            println!(
                "{USAGE}\n--small-product-visibility includes the five-unit surplus for P <= 38."
            );
            return Ok(());
        }
    }
    let (args, frontier) = match args.as_slice() {
        [args @ .., flag] if flag.starts_with("--") => {
            let frontier = match flag.as_str() {
                "--hall-cover" => Frontier::HallCover,
                "--two-final" => Frontier::TwoFinal,
                "--rank-loss" => Frontier::RankLoss,
                "--rounded-covers" => Frontier::RoundedCovers,
                "--strict-incidence" => Frontier::StrictIncidence,
                "--frequent-surplus" => Frontier::FrequentSurplus,
                "--small-product-visibility" => Frontier::SmallProductVisibility,
                _ => return Err(USAGE.to_owned()),
            };
            (args, frontier)
        }
        args => (args, Frontier::JointReserve),
    };
    let [name, mode, cap] = args else {
        return Err(USAGE.to_owned());
    };
    if name != "joint-reserve" || (mode != "count" && mode != "cases") {
        return Err(USAGE.to_owned());
    }
    let cap: Num = cap
        .parse()
        .map_err(|_| "CAP must be a nonnegative integer")?;
    if !(0..=i32::MAX.into()).contains(&cap) {
        return Err("CAP must be between 0 and 2147483647".to_owned());
    }
    let mut out = BufWriter::new(io::stdout().lock());
    if mode == "count" {
        let count = scan(cap, frontier, None)?;
        writeln!(out, "{count}").map_err(|e| e.to_string())?;
    } else {
        let mut status = Ok(());
        scan(
            cap,
            frontier,
            Some(&mut |row| {
                if status.is_ok() {
                    let [c, n0, n1, n4, m4, q4, t0, p, q1, e4, r9, r16, r25, d] = row;
                    status = writeln!(
                        out,
                        "{c} {n0} {n1} {n4} {m4} {q4} {t0} {p} {q1} {e4} {r9} {r16} {r25} {d}"
                    );
                }
            }),
        )?;
        status.map_err(|e| e.to_string())?;
    }
    out.flush().map_err(|e| e.to_string())
}

fn main() {
    if let Err(message) = run() {
        eprintln!("{message}");
        std::process::exit(2);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn strict_equality_requires_more_directions_than_products() {
        assert_eq!(cover_floor(0, 39, Frontier::StrictIncidence), 121);
        assert_eq!(cover_floor(0, 40, Frontier::StrictIncidence), 120);
        assert_eq!(cover_floor(1, 39, Frontier::StrictIncidence), 122);
        assert_eq!(cover_floor(0, 39, Frontier::RoundedCovers), 120);
    }

    #[test]
    fn frequent_surplus_visibility_uses_the_proved_strict_threshold() {
        assert_eq!(cover_floor(0, 37, Frontier::FrequentSurplus), 122);
        assert_eq!(cover_floor(0, 38, Frontier::FrequentSurplus), 121);
        assert_eq!(cover_floor(1, 39, Frontier::FrequentSurplus), 122);
        assert_eq!(cover_floor(2, 39, Frontier::FrequentSurplus), 124);
        assert_eq!(cover_floor(4, 40, Frontier::FrequentSurplus), 127);
    }

    #[test]
    fn frequent_surplus_matches_frozen_projection() {
        for (cap, expected) in [(445, 0), (446, 0), (447, 32), (448, 622)] {
            let mut rows = 0;
            let emitted = scan(cap, Frontier::FrequentSurplus, Some(&mut |_| rows += 1)).unwrap();
            assert_eq!(emitted, rows);
            assert_eq!(
                scan(cap, Frontier::FrequentSurplus, None).unwrap(),
                expected
            );
            assert_eq!(rows, expected);
        }
    }

    #[test]
    fn small_product_visibility_changes_only_the_38_product_zero_frequency_boundary() {
        for c in 0..=64 {
            for p in 0..=128 {
                let previous = cover_floor(c, p, Frontier::FrequentSurplus);
                let difference = Num::from(c == 0 && p == 38);
                assert_eq!(
                    cover_floor(c, p, Frontier::SmallProductVisibility),
                    previous + difference
                );
            }
        }
    }

    #[test]
    fn small_product_count_matches_cases() {
        for (cap, expected) in [(445, 0), (446, 0), (447, 23), (448, 502)] {
            let mut rows = 0;
            let emitted = scan(
                cap,
                Frontier::SmallProductVisibility,
                Some(&mut |_| rows += 1),
            )
            .unwrap();
            assert_eq!(emitted, rows);
            assert_eq!(rows, expected);
            assert_eq!(
                scan(cap, Frontier::SmallProductVisibility, None).unwrap(),
                expected
            );
        }
    }

    #[test]
    fn strict_count_matches_cases_and_preserves_rounded_frontier() {
        for (cap, expected, rounded) in [(443, 0, 18), (444, 0, 305), (445, 38, 2635)] {
            let mut rows = 0;
            scan(cap, Frontier::StrictIncidence, Some(&mut |_| rows += 1)).unwrap();
            assert_eq!(scan(cap, Frontier::StrictIncidence, None).unwrap(), rows);
            assert_eq!(rows, expected);
            assert_eq!(scan(cap, Frontier::RoundedCovers, None).unwrap(), rounded);
        }
    }
}
