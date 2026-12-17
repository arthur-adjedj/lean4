#!/usr/bin/env python3
"""usage: cmp.py <runA> <runB> [n] — per-file instruction deltas (B - A), largest first."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from agg import load
a, _, _ = load(sys.argv[1]); b, _, _ = load(sys.argv[2])
n = int(sys.argv[3]) if len(sys.argv) > 3 else 12
common = sorted(set(a) & set(b))
d = sorted(((b[k] - a[k]), k) for k in common)
tot = sum(x for x, _ in d)
print(f"total delta {tot/1e9:+.3f}G over {len(common)} files; sum of negatives {sum(x for x,_ in d if x<0)/1e9:+.3f}G, positives {sum(x for x,_ in d if x>0)/1e9:+.3f}G")
print("most negative:")
for x, k in d[:n]: print(f"  {x/1e9:+8.3f}G {100*x/a[k]:+6.2f}%  {k[4:]}")
print("most positive:")
for x, k in d[-n:][::-1]: print(f"  {x/1e9:+8.3f}G {100*x/a[k]:+6.2f}%  {k[4:]}")
