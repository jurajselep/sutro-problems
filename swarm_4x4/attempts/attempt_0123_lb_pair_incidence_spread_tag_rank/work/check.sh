#!/bin/bash
set -eu
export LEAN_PATH="$PWD/work/lib:$PWD/../attempt_0103_lb_pair_incidence_shared_pair_masks/work/leanlib:$PWD/../../lean_proj/.lake/build/lib/lean"
exec "$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean" "$@"
