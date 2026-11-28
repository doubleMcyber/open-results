"""Round 2 ratio grid: same cost model as ratio.py, with the V2-1/V2-2 call counts.
cost(k) = calls * pad * f + s, k = A f + s, pad = 2^max(0, m - s) for W = 2^m."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import math
from fractions import Fraction
from core import window, srep_frac, drank
from core_v2 import calls_i_v2, calls_ii_v2
from search import intervals
from ratio import odd_floor

_tail = {}
ZMAX = 71          # every m with s_rep = 0 is <= 69; m <= 71 are handled one at a time


def tail_of(m):
    if m not in _tail:
        _tail[m] = srep_frac(m)[0]
    return _tail[m]


def exact_N(mode, k, m, f, L=None, e=None):
    w = window(m)
    t = tail_of(m)
    if mode == 'i':
        c, A = calls_i_v2(m, w, t)
    else:
        c, A, _ = calls_ii_v2(m, L, e, w, t)
    s = k - A * f
    assert s >= 0 and f >= 1
    return c * (1 << max(0, m - s)) * f + s


def grid_i(k):
    """Exhaustive, exact."""
    best = None
    m = 3
    while 2 * m <= k:
        w = window(m)
        c, A = calls_i_v2(m, w, tail_of(m))
        for f in range(1, k // A + 1):
            s = k - A * f
            N = c * (1 << max(0, m - s)) * f + s
            if best is None or N < best[0]:
                best = (N, m, f, s)
        m += 2
    return best


def brute_ii(k, Lmax=64, emax=256):
    best = None
    for e in range(1, emax + 1):
        for L in range(2, Lmax + 1):
            D = drank(L, 1 << e)
            m = 3
            while 2 * (m + D - 1) <= k:
                w = window(m)
                c, A, _ = calls_ii_v2(m, L, e, w, tail_of(m))
                for f in range(1, k // A + 1):
                    s = k - A * f
                    N = c * (1 << max(0, m - s)) * f + s
                    if best is None or N < best[0]:
                        best = (N, m, L, e, f, s)
                m += 2
    return best


def intervals_v2(mmax):
    """Round 1 intervals (constant r and b), with every m <= ZMAX split off as its own interval,
    so the stage count (b or 4b) is constant on each interval. Yields (r, b, lo, hi, zero_tail)."""
    for (r, b, lo, hi) in intervals(mmax):
        if lo <= ZMAX:
            for m in range(lo, min(hi, ZMAX) + 1, 2):
                yield r, b, m, m, window(m)['u'] <= 0
            if hi > ZMAX:
                yield r, b, ZMAX + 2, hi, False
        else:
            yield r, b, lo, hi, False


class LE:
    def __init__(self, L, e):
        self.L, self.e = L, e
        self.D = L * ((1 << e) - 2) + 2
        self.E = e * (L - L // 2)
        self.p = float((1 + e) ** L)

    def A(self, m):
        return 2 * (m + self.D - 1)

    def calls(self, m, S, z):
        mf = float(m)
        main = float(S) * self.D * (self.p + math.ldexp(mf, -self.E))
        if z:
            return main
        tail = 0.0 if m <= 10**5 else 1.0 / (2.0 * mf ** 3)
        return main + 4.0 * tail * 2.0 * (mf + self.D - 1)

    def G(self, m, S, z):
        A = self.A(m)
        g = A - self.calls(m, S, z)
        if abs(g) < 1e-6 * A:
            t = Fraction(0) if (z or m <= 10**5) else Fraction(1, 2 * m ** 3)
            c = S * self.D * (Fraction((1 + self.e) ** self.L) + Fraction(m, 1 << self.E)) + 4 * t * A
            g = float(A - c)
        return g


def grid_ii(ks, emax=256, Lmax=64):
    """{k: (delta, (m, L, e, f))} with delta = N - k (float screen); recompute with exact_N."""
    ks = sorted(ks)
    kmax = ks[-1]
    ivs = list(intervals_v2(kmax // 2))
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
            pref, run, vals, Ss = [], None, [], []
            for (r, b, lo, hi, z) in ivs:
                S = b if z else 4 * b
                Ss.append(S)
                vlo, vhi = -T.G(lo, S, z), -T.G(hi, S, z)
                cand = (vlo, lo) if vlo <= vhi else (vhi, hi)
                if run is None or cand[0] < run[0]:
                    run = cand
                pref.append(run)
                vals.append(vhi)
            winners = [ii for ii in range(len(ivs)) if vals[ii] < 0]
            for k in ks:
                if 2 * (2 + D) > k:
                    continue
                # padded f = 1 options for small m (s = k - A < m)
                for ii in range(len(ivs)):
                    r, b, lo, hi, z = ivs[ii]
                    if lo > ZMAX:
                        break
                    m = lo
                    A = T.A(m)
                    s = k - A
                    if 0 <= s < m:
                        offer(k, T.calls(m, Ss[ii], z) * 2.0 ** (m - s) + s - k, (m, L, e, 1))
                mmax1 = odd_floor((k - 2 * D + 2) // 3)
                if mmax1 < 3:
                    continue
                idx = 0
                while idx + 1 < len(ivs) and ivs[idx + 1][2] <= mmax1:
                    idx += 1
                r, b, lo, hi, z = ivs[idx]
                S = Ss[idx]
                if idx > 0:
                    v, m = pref[idx - 1]
                    offer(k, v, (m, L, e, 1))
                for m in (lo, min(hi, mmax1)):
                    offer(k, -T.G(m, S, z), (m, L, e, 1))
                for ii in winners:
                    r, b, lo, hi, z = ivs[ii]
                    S = Ss[ii]
                    if ii > idx or 5 * lo + 4 * D - 4 > k:
                        break
                    Ahi = T.A(hi)
                    fa = (k - hi) // Ahi
                    fb = (k - lo) // (2 * lo + 2 * D - 2)
                    cc = float(S) * D * math.ldexp(1.0, -T.E)
                    kap = 2.0 * D - 2 - float(S) * D * T.p
                    den = (2 - cc) * (D - 1) - kap
                    fs = {fa, fa + 1, fb}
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
                        G = T.G(m, S, z)
                        if G <= 0:
                            continue
                        offer(k, -f * G, (m, L, e, f))
    return best
