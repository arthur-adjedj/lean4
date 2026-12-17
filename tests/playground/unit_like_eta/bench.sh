#!/usr/bin/env bash
# usage: bench.sh <variant> <outdir> <filelist> [parallelism] [stats]
# Elaborates every file of <filelist> (paths such as `src/Init/Core.lean`) with the stage1 `lean`
# under the given `LEAN_UNITLIKE_VARIANT`, recording user-space instructions and task-clock per
# file via `perf stat`. Set `SNAP` to a frozen copy of the checkout to keep the workload stable
# while editing sources; `stats` (1 or 2) sets `LEAN_UNITLIKE_STATS`.
set -u
ROOT="${ROOT:-$(cd "$(dirname "$0")/../../.." && pwd)}"
SNAP="${SNAP:-$ROOT}"
VARIANT="$1"; OUT="$2"; LIST="$3"; PAR="${4:-48}"; STATS="${5:-}"
mkdir -p "$OUT"
export LEAN_UNITLIKE_VARIANT="$VARIANT"
if [ -n "$STATS" ]; then export LEAN_UNITLIKE_STATS="$STATS"; fi
export ROOT OUT SNAP
run_one() {
  f="$1"
  id="$(echo "$f" | tr '/' '_')"
  perf stat -x, -e instructions:u,task-clock -o "$OUT/$id.perf" \
    "$ROOT/build/release/stage1/bin/lean" --root="$SNAP/src" -Dinterpreter.prefer_native=false -Dpp.rawOnError=true "$SNAP/$f" \
    > "$OUT/$id.out" 2> "$OUT/$id.err"
  echo "$? $f" >> "$OUT/exit_codes"
}
export -f run_one
rm -f "$OUT/exit_codes"
xargs -a "$LIST" -P "$PAR" -I{} bash -c 'run_one {}'
