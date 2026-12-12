#!/bin/sh
# Use a private, disposable copy because the enumerators produce intermediate files.
set -eu
cd "$(dirname "$0")"
mode=${1:-all}
case "$mode" in
  lean) lean -j1 A399138.lean; lean -j1 HeightProfiles.lean; exit 0 ;;
  all|points|seven|eight|catalogues|partial|list) ;;
  *) echo "Usage: sh replay.sh [list|points|lean|catalogues|seven|eight|partial|all]" >&2; exit 2 ;;
esac
if [ "$mode" = list ]; then
  printf '%s\n' "points     Check the two coordinate lists in Python" "lean       Check both Lean files with Lean 4.24.0" "catalogues Regenerate and compare the four planar catalogues in Node.js" "seven      Catalogues and exclusion of 89 points" "eight      Catalogues and exclusion of 119 points" "partial    Conditional results at 118 points, no claim of upper bound 117" "all        Run every check, including Lean"
  exit 0
fi
if [ -n "${PYTHONOPTIMIZE:-}" ]; then echo "Unset PYTHONOPTIMIZE to enable assertions." >&2; exit 2; fi
if [ "$mode" = all ]; then lean -j1 A399138.lean; lean -j1 HeightProfiles.lean; fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp -R proof "$tmp/working"
cd "$tmp/working"
if [ "$mode" = points ] || [ "$mode" = all ]; then
  python3 sanity.py
  python3 verify.py 7 data/nishida7.json
  python3 verify.py 8 data/s8_311.json
fi
if [ "$mode" = points ]; then exit 0; fi
node enum.js
if [ "$mode" = seven ] || [ "$mode" = all ]; then
  node corner_proof.js 7
  python3 refine.py
  node ap_proof.js
  python3 checkcorner.py 7
  node checkap.js
fi
if [ "$mode" = eight ] || [ "$mode" = all ]; then
  python3 corner119.py
  node ties.js 8
  python3 check_ties.py
  python3 inputs.py > tables.txt
  export OMP_NUM_THREADS=${OMP_NUM_THREADS:-6}
  for prog in four check_four; do
    g++ -std=c++17 -O3 -march=native -fopenmp "$prog.cpp" -o "$prog"
    "./$prog" < tables.txt > "$prog.out"
    cat "$prog.out"
  done
  grep -Fq 'tested 10015 x 79968, pass 378835965, triples 13461443, quad 0, leaves 0' four.out
  grep -Fq 'A,C pairs 800879520, passed 338684281, ABC 20774556, ABCD 0' check_four.out
fi
if [ "$mode" = partial ] || [ "$mode" = all ]; then
  node roots118.js 8
  python3 caseA118.py
  python3 profiles.py
fi
echo "Completed $mode."
