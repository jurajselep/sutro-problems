#!/bin/bash
export LEAN_PATH=$PWD/work/cache:$PWD/../../attempts/attempt_0081_lb_cheap_eviction_first_final_output/work/olean:$PWD/../../lean_proj/.lake/build/lib/lean
exec ~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean "$@"
