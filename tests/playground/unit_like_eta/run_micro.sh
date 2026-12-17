#!/usr/bin/env bash
# usage: run_micro.sh <outfile.tsv> <variant>...
# For every (variant, case) measures user instructions at two iteration counts and prints the slope
# (instructions per failing `isDefEq`), which cancels startup/import costs.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
LEAN="${LEAN:-$HERE/../../../build/release/stage1/bin/lean}"
OUT="$1"; shift
export HERE LEAN
one() {
  v="$1"; file="$2"; n1="$3"; n2="$4"; label="$5"
  i1=$(LEAN_UNITLIKE_VARIANT=$v MICRO_CASE="$label" MICRO_N=$n1 perf stat -x, -e instructions:u "$LEAN" "$HERE/$file" 2>&1 >/dev/null | grep instructions | cut -d, -f1)
  i2=$(LEAN_UNITLIKE_VARIANT=$v MICRO_CASE="$label" MICRO_N=$n2 perf stat -x, -e instructions:u "$LEAN" "$HERE/$file" 2>&1 >/dev/null | grep instructions | cut -d, -f1)
  echo -e "$v\t$label\t$(( (i2 - i1) / (n2 - n1) ))"
}
export -f one
{
  for v in "$@"; do
    while IFS= read -r label; do printf '%s\0%s\0%s\0%s\0%s\0' "$v" unitlike_micro.lean 2000 12000 "$label"; done < "$HERE/labels_micro.txt"
    while IFS= read -r label; do printf '%s\0%s\0%s\0%s\0%s\0' "$v" unitlike_patho.lean 20 120 "$label"; done < "$HERE/labels_patho.txt"
  done
} | xargs -0 -n 5 -P 24 bash -c 'one "$@"' _ > "$OUT"
