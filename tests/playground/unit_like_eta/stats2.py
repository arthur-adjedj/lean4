#!/usr/bin/env python3
"""usage: stats2.py <outdir> — aggregate round-2 UNITLIKE_STATS / UNITLIKE_HEAD lines."""
import sys, os, glob, collections
d = sys.argv[1]
tot = [0] * 64
heads = collections.Counter()
nfiles = 0
for p in glob.glob(os.path.join(d, '*.err')):
    for line in open(p, errors='replace'):
        if line.startswith('UNITLIKE_STATS '):
            xs = [int(x) for x in line[len('UNITLIKE_STATS '):].strip().strip('[]').split(',')]
            for i, x in enumerate(xs): tot[i] += x
            nfiles += 1
        elif line.startswith('UNITLIKE_HEAD '):
            _, k, v = line.rsplit(None, 2)
            heads[k] += int(v)
names = {0: 'calls', 1: 'term-level reject via t', 2: 'term-level reject via s (t unknown)',
         3: 'type quick reject (before instantiateMVars)', 4: 'type quick reject (after instantiateMVars)', 5: 'type head stuck on mvar',
         24: 'survive quick checks: type has mvar', 25: 'survive quick checks: type has fvar, no mvar', 26: 'survive quick checks: closed type',
         6: 'slow path entered (incl. nested)', 7: 'slow: rejected right after whnf', 8: 'slow: stuck right after whnf',
         9: 'slow: pi telescope', 10: 'slow: structure fields examined', 11: 'slow: lazy walk fell back to telescope',
         12: 'slow result true', 13: 'slow result false', 14: 'slow result undef',
         15: 'Bool cache miss', 16: 'Bool cache hit', 17: 'scoped cache miss', 18: 'scoped cache hit',
         19: 'trans cache miss', 20: 'trans cache hit', 27: 'all cache miss', 28: 'all cache hit', 29: 'eager core invocations',
         21: 'unit-like = true (top level)', 22: 'final defeq success', 23: 'true with mvars in type',
         32: 'ns term-level check', 33: 'ns inferType', 34: 'ns type-level decision',
         40: 'VIOLATION term reject (t) but reference true', 41: 'VIOLATION term reject (s) but reference success',
         42: 'VIOLATION type quick reject/stuck but reference true', 43: 'VIOLATION variant disagrees with reference'}
calls = tot[0] or 1
print(f"files with stats: {nfiles}")
for i in names:
    v = tot[i]
    if i in (32, 33, 34):
        print(f"{names[i]:52s} {v/1e9:12.3f} s   ({v/calls:8.1f} ns/call)")
    else:
        print(f"{names[i]:52s} {v:12d}   {100*v/calls:7.3f}%")
kinds = sorted({k.split('.')[0] for k in heads})
for kind in kinds:
    items = [(k[len(kind)+1:], v) for k, v in heads.items() if k.split('.')[0] == kind]
    items.sort(key=lambda kv: -kv[1])
    s = sum(v for _, v in items)
    print(f"\n== top heads [{kind}] total={s}")
    for k, v in items[:20]:
        print(f"   {v:9d} {100*v/(s or 1):5.1f}%  {k}")
