BASE=$(realpath ../../attempts/attempt_0602*/work/test/.lake/build/lib/lean)
mkdir -p work/cache
cp -as "$BASE/Matmul4x4" work/cache/ 2>/dev/null || :
export LEAN_PATH="$PWD/work/cache"
