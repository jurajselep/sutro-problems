#!/usr/bin/env bash
set -eu
cache="$PWD"/../../attempts/attempt_0100_lb_quadratic_lifetimes_suffix_rank_separator/work/clean-project/.lake/build/lib/lean
local_cache="$PWD/work/olean"
mkdir -p "$local_cache/Matmul4x4/Proofs"
for artifact in "$cache"/Matmul4x4/Proofs/*.olean "$cache"/Matmul4x4/Locked/*.olean; do
    relative="${artifact#"$cache"/}"
    mkdir -p "$local_cache/$(dirname "$relative")"
    if [ ! -e "$local_cache/$relative" ]; then ln -s "$artifact" "$local_cache/$relative"; fi
done
export LEAN_PATH="$local_cache"
lean -o "$local_cache/Matmul4x4/Proofs/ResidentAutomaton.olean" candidate/lean/Matmul4x4/Proofs/ResidentAutomaton.lean
lean -o "$local_cache/Matmul4x4/LowerBound.olean" candidate/lean/Matmul4x4/LowerBound.lean
lean work/Audit.lean
