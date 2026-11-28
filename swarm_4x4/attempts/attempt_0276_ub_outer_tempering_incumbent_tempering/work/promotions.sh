#!/bin/bash
set -u
common=(--left 19 --right 82 --workers 1 --band 20 --promote 6)
for spec in '46 1 3' '30 1 2' '36 1 2' '42 1 2' '49 1 2' '28 1 1' '59 1 1' '53 1 1' '25 1 1' '22 1 1' '56 1 1'; do
    read -r v lo hi <<< "$spec"
    bash work/run.sh "promote-$v" "${common[@]}" --trees --routes --color "$v" "$lo" "$hi" --seconds 10
done
