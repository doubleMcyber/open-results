"""Ratio grid: min over templates, f >= 1, s >= 0 of cost(k)/k at k = 2^j (PREREG item 4).
cost(k) = calls * pad(s) * f + s, k = A f + s, T(f) = f, pad = 2^max(0, m - s) for W = 2^m."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import math
from fractions import Fraction
from core import window, srep_frac, calls_i, calls_ii, drank, r_of
from search import intervals, b_at

_tail_cache = {}


def tail_exact_rule(m):
    if m not in _tail_cache:
        _tail_cache[m] = srep_frac(m)[0]
    return _tail_cache[m]


def exact_N(mode, k, m, f, L=None, e=None):
    w = window(m)
    tail = tail_exact_rule(m)
    if mode == 'i':
        c, A = calls_i(m, w, tail)
    else:
        c, A, _ = calls_ii(m, L, e, w, tail)
    s = k - A * f
    assert s >= 0 and f >= 1
    pad = 1 << max(0, m - s)
    return c * pad * f + s


# ---------------- mode i: brute force (k <= 4096) ----------------

def grid_i(k):
    best = None
    m = 3
    while 2 * m <= k:
        w = window(m)
        tail = tail_exact_rule(m)
        c, A = calls_i(m, w, tail)
        for f in range(1, k // A + 1):
            s = k - A * f
            N = c * (1 << max(0, m - s)) * f + s
            if best is None or N < best[0]:
                best = (N, m, f, s)
        m += 2
    return best


# ---------------- mode ii ----------------

def brute_ii(k, Lmax=64, emax=256):
    """Exhaustive for small k (exact)."""
    best = None
    for e in range(1, emax + 1):
        for L in range(2, Lmax + 1):
            D = drank(L, 1 << e)
            if 2 * (3 + D - 1) > k:
                continue
            m = 3
            while 2 * (m + D - 1) <= k:
                w = window(m)
                c, A, _ = calls_ii(m, L, e, w, tail_exact_rule(m))
                for f in range(1, k // A + 1):
                    s = k - A * f
                    N = c * (1 << max(0, m - s)) * f + s
                    if best is None or N < best[0]:
                        best = (N, m, L, e, f, s)
                m += 2
    return best


class LE:
    """Float model of one (L, e) template family."""
    def __init__(self, L, e):
        self.L, self.e = L, e
        self.D = L * ((1 << e) - 2) + 2
        t = L // 2
        self.E = e * (L - t)
        self.p = float((1 + e) ** L)

    def calls(self, m, b):
        m_f = float(m)
        main = 4.0 * b * self.D * (self.p + math.ldexp(m_f, -self.E))
        A = 2.0 * (m_f + self.D - 1)
        tail = 0.0 if m <= 10**5 else 1.0 / (2.0 * m_f ** 3)
        return main + 4.0 * tail * A

    def A(self, m):
        return 2 * (m + self.D - 1)

    def G(self, m, b):
        """A - calls, float, recomputed exactly when the float difference cancels."""
        A = self.A(m)
        g = A - self.calls(m, b)
        if abs(g) < 1e-6 * A:
            t = Fraction(0) if m <= 10**5 else Fraction(1, 2 * m ** 3)
            c = 4 * b * self.D * (Fraction((1 + self.e) ** self.L) + Fraction(m, 1 << self.E)) + 4 * t * A
            g = float(A - c)
        return g


def odd_floor(x):
    x = int(x)
    return x if x % 2 else x - 1


def grid_ii(ks, emax=256, Lmax=64, log=None):
    """Returns {k: (delta, cand)}, delta = N - k (float), cand = (m, L, e, f)."""
    ks = sorted(ks)
    kmax = ks[-1]
    ivs = list(intervals(kmax // 2))
    best = {k: None for k in ks}

    def offer(k, N, cand):
        if best[k] is None or N < best[k][0]:
            best[k] = (N, cand)

    for e in range(1, emax + 1):
        for L in range(2, Lmax + 1):
            T = LE(L, e)
            D = T.D
            if 2 * (2 + D) > kmax:
                continue
            # per-interval endpoint values of calls - A (f = 1, no pad)
            pref = []   # prefix min over full intervals: (value, m)
            run = None
            vals = []
            for (r, b, lo, hi) in ivs:
                vlo = -T.G(lo, b)
                vhi = -T.G(hi, b)
                cand = (vlo, lo) if vlo <= vhi else (vhi, hi)
                if run is None or cand[0] < run[0]:
                    run = cand
                pref.append(run)
                vals.append(vhi)
            winners = [ii for ii in range(len(ivs)) if vals[ii] < 0]
            idx = 0
            for k in ks:
                if 2 * (2 + D) > k:
                    continue
                mmax1 = odd_floor((k - 2 * D + 2) // 3)
                if mmax1 < 3:
                    b = b_at(3, 3)
                    s = k - T.A(3)
                    offer(k, T.calls(3, b) * 2.0 ** (3 - s) - T.A(3), (3, L, e, 1))
                    continue
                while idx + 1 < len(ivs) and ivs[idx + 1][2] <= mmax1:
                    idx += 1
                r, b, lo, hi = ivs[idx]
                if idx > 0:
                    v, m = pref[idx - 1]
                    offer(k, v, (m, L, e, 1))
                for m in (lo, min(hi, mmax1)):
                    offer(k, -T.G(m, b), (m, L, e, 1))
                # f >= 2 on intervals that win at their right end
                for ii in winners:
                    r, b, lo, hi = ivs[ii]
                    if ii > idx or 5 * lo + 4 * D - 4 > k:
                        break
                    Ahi = T.A(hi)
                    fa = (k - hi) // Ahi
                    fb = (k - lo) // (2 * lo + 2 * D - 2)
                    cc = 4.0 * b * D * math.ldexp(1.0, -T.E)
                    alpha = 4.0 * b * D * T.p
                    kap = 2.0 * D - 2 - alpha
                    den = (2 - cc) * (D - 1) - kap
                    fs = set([fa, fa + 1, fb])
                    if den > 0 and cc < 2:
                        fst = (math.sqrt((2 - cc) * (k + D - 1) / den) - 1) / 2
                        for d in range(-3, 4):
                            fs.add(int(fst) + d)
                    for f in fs:
                        if f < 2 or f > fb:
                            continue
                        mu = (k - (2 * D - 2) * f) // (2 * f + 1)
                        m = min(hi, odd_floor(mu))
                        if m < lo:
                            continue
                        G = T.G(m, b)
                        if G <= 0:
                            continue
                        offer(k, -f * G, (m, L, e, f))
        if log and e % 32 == 0:
            print('grid_ii e', e, file=log, flush=True)
    return best
