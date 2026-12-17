#!/usr/bin/env python3
"""usage: table.py <tsv> [variant order...] — instructions per failing isDefEq, per case and variant."""
import sys, os, collections
rows = collections.defaultdict(dict)
order = []
for line in open(sys.argv[1]):
    parts = line.rstrip('\n').split('\t')
    if len(parts) != 3: continue
    v, label, n = parts
    try: rows[label][v] = int(n)
    except ValueError: continue
    if label not in order: order.append(label)
variants = sys.argv[2:] or sorted({v for r in rows.values() for v in r}, key=int)
labels = [l.rstrip('\n') for f in ('labels_micro.txt', 'labels_patho.txt') for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), f))]
print(f"{'case':38s}" + ''.join(f"{'v'+v:>9s}" for v in variants) + "   (k instructions / check)")
for l in labels:
    if l not in rows: continue
    print(f"{l:38s}" + ''.join(f"{rows[l].get(v, 0)/1000:9.1f}" for v in variants))
