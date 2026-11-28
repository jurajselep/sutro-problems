#!/bin/sh
set -eu
export XDG_CACHE_HOME="$PWD/work/cache"
scan=$(../../scripts/extremal-scan --print-binary joint-reserve)
"$scan" joint-reserve cases 444 --rank-loss > work/rank_loss444.tsv
"$scan" joint-reserve cases 444 --rounded-covers > work/rounded444.tsv
"$scan" joint-reserve cases 445 --strict-incidence > work/strict445.tsv
"$scan" joint-reserve cases 447 --frequent-surplus > work/frequent447.tsv
sed 's/frontier == Frontier::FrequentSurplus \&\& 4 \* products < 152 + 3 \* frequent + quarters/frontier == Frontier::FrequentSurplus \&\& (products <= 38 || 4 * products < 152 + 3 * frequent + quarters)/' \
    ../../scripts/joint_reserve.rs > work/visibility_scan.rs
rustc --edition=2021 -C opt-level=3 work/visibility_scan.rs -o work/visibility_scan
work/visibility_scan joint-reserve cases 447 --frequent-surplus > work/visibility447.tsv
python3 -B work/quotient_rows.py
