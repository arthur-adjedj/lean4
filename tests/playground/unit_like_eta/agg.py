#!/usr/bin/env python3
"""usage: agg.py <outdir>...   — sums instructions / task-clock per run directory; reports failures.
The first directory is the reference; deltas are computed over the files present in both."""
import sys, os, glob

EXCLUDE = ('Lean_Meta_Basic.lean', 'Lean_Meta_ExprDefEq.lean', 'Lean_Shell.lean')

def load(d):
    ins = {}; clk = {}
    for p in glob.glob(os.path.join(d, '*.perf')):
        name = os.path.basename(p)[:-5]
        if name.endswith(EXCLUDE): continue
        for line in open(p):
            parts = line.strip().split(',')
            if len(parts) < 3: continue
            if parts[2].startswith('instructions'):
                try: ins[name] = int(parts[0])
                except ValueError: pass
            elif parts[2].startswith('task-clock'):
                try: clk[name] = float(parts[0])
                except ValueError: pass
    fails = []
    ec = os.path.join(d, 'exit_codes')
    if os.path.exists(ec):
        for line in open(ec):
            c, f = line.split(' ', 1)
            if c != '0' and not f.strip().replace('/', '_').endswith(EXCLUDE): fails.append(f.strip())
    return ins, clk, fails

if __name__ == '__main__':
    base = None
    for d in sys.argv[1:]:
        ins, clk, fails = load(d)
        tot = sum(ins.values()); t = sum(clk.values()) / 1000
        if base is None: base = ins
        common = set(ins) & set(base)
        a = sum(ins[k] for k in common); b = sum(base[k] for k in common)
        # worst / best single-file relative change among files with > 1G instructions
        rel = sorted(((ins[k] - base[k]) / base[k], k) for k in common if base[k] > 1e9)
        worst = f"{100*rel[-1][0]:+.2f}% {rel[-1][1][4:]}" if rel else ''
        best = f"{100*rel[0][0]:+.2f}% {rel[0][1][4:]}" if rel else ''
        print(f"{os.path.basename(d.rstrip('/')):12s} files={len(ins):5d} fails={len(fails):3d} instr={tot/1e9:10.3f}G  delta={(a-b)/1e9:+9.3f}G ({100*(a-b)/b if b else 0:+.3f}%)  cpu={t:7.0f}s  best[{best}] worst[{worst}]")
        if fails: print("   failed:", fails[:8])
