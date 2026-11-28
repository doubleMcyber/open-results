import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from ratio import *
from fractions import Fraction
import json
raw = json.load(open('extras.json'))['ratio_grid_argmins']['ii']
for j in [142, 145, 150, 160, 175, 190, 200]:
    k = 2**j; a = raw[str(j)]; L0, e0, f0 = a['L'], a['e'], a['f']
    best = Fraction(exact_N('ii', k, int(a['m']) if not a['m'].startswith('log2') else None, f0, L0, e0), k)
    worse = 0; better = None
    for L in range(max(2, L0-2), L0+3):
        for e in range(max(1, e0-2), e0+3):
            T = LE(L, e)
            fs = sorted(set([1,2,3] + [max(1, int(f0*x)) for x in [0.25,0.5,0.7,0.8,0.9,0.95,1,1.05,1.1,1.25,1.5,2,4]] + list(range(max(1,f0-5), f0+6))))
            for f in fs:
                mu = (k - (2*T.D - 2)*f)//(2*f+1)
                m = odd_floor(mu)
                for mm in (m, m-2, m-4):
                    if mm < 3: continue
                    N = exact_N('ii', k, mm, f, L, e)
                    rr = Fraction(N, k)
                    if rr < best and (better is None or rr < better[0]):
                        better = (rr, mm, L, e, f)
    print(j, float(best), 'better found:' , None if better is None else (float(better[0]), float((best-better[0])/best), better[2:]))
