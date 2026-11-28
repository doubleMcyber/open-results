import sys, math
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.dirname(__import__("os").path.abspath(__file__))))
import calc
from fractions import Fraction
# (a) q-monomial coefficients reproduce the predictor on every count w = #{z_j = -1}
def check_h(m):
    r, mu, B, u, v, D, b = calc.window(m)
    N = min(D, m)
    c = [calc.gbinom(-u, i) for i in range(D + 1)]
    a = [sum((-2)**hh * c[hh - n] for hh in range(n, D + 1)) for n in range(N + 1)]
    gam = [Fraction((-1)**t) * sum(Fraction(a[n] * math.comb(m - t, n - t), 2**n) for n in range(t, N + 1)) for t in range(N + 1)]
    bad = 0
    for w in range(m + 1):
        bform = sum(a[n] * math.comb(w, n) for n in range(N + 1))
        qform = sum(gam[t] * sum((-1)**i * math.comb(w, i) * math.comb(m - w, t - i) for i in range(t + 1)) for t in range(N + 1))
        if bform != qform: bad += 1
        if u <= w <= v and bform != (-1)**(w - u): bad += 1000
    nz = [t for t in range(N + 1) if gam[t] != 0]
    hq, hy, nzt = calc.h_exact(m, u, D)
    assert nz == nzt
    return m, bad, len(nz), nz[:6], nz[-3:]
for m in (3, 5, 7, 33, 129, 131, 511):
    print("h-check", check_h(m))
# (b) mode (ii) global with tau = 0 everywhere (F3 sensitivity)
calc.tau = lambda m, u, v, rule=None: (Fraction(0), "zero")
g0 = calc.global_ii()
print("global ii tau=0", g0[0], g0[1][:3])
