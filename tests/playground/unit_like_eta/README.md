# Unit-like eta experiments

Scaffolding used to compare implementations of `isDefEqUnitLike` (`src/Lean/Meta/ExprDefEq.lean`).
All variants live in one binary and are selected with `LEAN_UNITLIKE_VARIANT` (see the docstring of
`isUnitLikeType` for the list; `1` is the base implementation, `0` the rule on `master`).
`LEAN_UNITLIKE_STATS=1` prints counters at exit, `=2` additionally checks every quick verdict
against an uncached reference implementation.

- `bench.sh <variant> <outdir> <filelist>`: elaborates source files under `perf stat`.
  `agg.py <outdir>...` sums instruction counts (first directory is the reference),
  `cmp.py <a> <b>` lists per-file differences, `stats2.py <outdir>` aggregates the counters.
- `run_micro.sh <out.tsv> <variant>...` + `table.py <out.tsv>`: instructions per failing `isDefEq`
  for the type shapes in `unitlike_micro.lean` and the worst cases in `unitlike_patho.lean`.
- `unitlike_sem.lean`: prints the verdict of the rule on many types; all variants implementing the
  full rule must agree.
