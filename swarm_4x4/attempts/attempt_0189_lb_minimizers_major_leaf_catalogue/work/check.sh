#!/bin/bash
set -eu
a=$(cd "$(dirname "$0")/.." && pwd)
base=$(realpath "$a"/../attempt_0171*/work/from_source/.lake/build/lib/lean)
export LEAN_PATH="$a/work/obj:$base"
name=${1:-MajorLeafCatalogue}
exec lean +leanprover/lean4:v4.36.0 --root="$a/candidate/lean" -o "$a/work/obj/Matmul4x4/Proofs/$name.olean" "$a/candidate/lean/Matmul4x4/Proofs/$name.lean"
