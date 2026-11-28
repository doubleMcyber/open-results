import json, sys
import os
# Usage: python3 -I diff_ab_v2.py [A.json B.json]; defaults are the published files in data/round2/.
DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'data', 'round2')
fa, fb = sys.argv[1:3] if len(sys.argv) >= 3 else (os.path.join(DATA, 'A_results_v2.json'), os.path.join(DATA, 'B_results_v2.json'))
a = json.load(open(fa)); b = json.load(open(fb))
FLOAT = {'s_rep_frac', 'log2log2_W_paper', 'calls_i', 'calls_ii'}
def norm(k, v):
    if v is None or isinstance(v, bool): return v
    s = str(v)
    if k in FLOAT or s.startswith('log2:'):
        t = s[5:] if s.startswith('log2:') else s
        try: return ('f', float(f'{float(t):.6g}'))
        except ValueError: return s
    return s
bad = 0
sa = {s['id']: s for s in a['sets']}; sb = {s['id']: s for s in b['sets']}
for i in range(1, 21):
    for k in sorted(set(sa[i]) | set(sb[i])):
        va, vb = norm(k, sa[i].get(k)), norm(k, sb[i].get(k))
        if va != vb:
            bad += 1; print(f'set {i} {k}: A={sa[i].get(k)!r} B={sb[i].get(k)!r}')
for mode in ('i', 'ii'):
    if a['global'][mode] != b['global'][mode]:
        bad += 1; print('global', mode, 'A', a['global'][mode], 'B', b['global'][mode])
for mode in ('i', 'ii'):
    ga, gb = a['ratio_grid'][mode], b['ratio_grid'][mode]
    for j in sorted(set(ga) | set(gb), key=int):
        if norm('calls_i', ga.get(j)) != norm('calls_i', gb.get(j)):
            print(f'ratio {mode} j={j}: A={ga.get(j)} B={gb.get(j)}')
print('at_crossover A', a['ratio_grid']['at_crossover'], 'B', b['ratio_grid']['at_crossover'])
print('set/global mismatches:', bad)
