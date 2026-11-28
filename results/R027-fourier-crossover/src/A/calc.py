#!/usr/bin/env python3
"""QC29 crossover calculator, worker A. Standard library only. Run: python3 -I calc.py
Formulas and citations: see NOTES.md. l = 2 throughout."""
import json, math, sys, time
from fractions import Fraction
from decimal import Decimal, getcontext

getcontext().prec = 140
OUT = __import__("os").path.dirname(__import__("os").path.abspath(__file__)) + "/"
TAIL_EXACT_MAX = 10**5
SETS = [(3,2,2),(5,2,2),(7,2,4),(9,3,2),(11,3,4),(33,4,4),(129,4,8),(511,5,8),(513,5,8),
        (1025,6,16),(4097,6,2**6),(65537,7,2**8),(2**20+1,8,2**10),(2**32+1,9,2**8),
        (2**64+1,9,2**13),(2**100+1,9,2**20),(2**150+1,9,2**30),(2**191+1,9,2**38),
        (2**200+1,10,2**40),(2**256+1,12,2**43)]

# ---------------------------------------------------------------- formatting
def log2_int(n):
    """log2 of a positive int, Decimal, accurate to ~30 digits."""
    bl = n.bit_length()
    if bl <= 200:
        return Decimal(n).ln() / Decimal(2).ln()
    top = n >> (bl - 200)
    return (Decimal(top).ln() / Decimal(2).ln()) + (bl - 200)

def log2_frac(x):
    x = Fraction(x)
    return log2_int(x.numerator) - log2_int(x.denominator)

def sig(x, n):
    """x: int, Fraction or Decimal -> string with n significant digits."""
    if isinstance(x, Fraction):
        d = Decimal(x.numerator) / Decimal(x.denominator)
    else:
        d = Decimal(x)
    return format(d, '.%dg' % n)

def fmt_int(n):
    if abs(n).bit_length() > 420:          # > 126 digits
        return "log2:" + sig(log2_int(abs(n)), 9)
    s = str(n)
    if len(s.lstrip('-')) <= 120:
        return s
    return "log2:" + sig(log2_int(n), 9)

def fmt_frac(x):
    x = Fraction(x)
    if x.denominator == 1:
        return fmt_int(x.numerator)
    return fmt_int(x.numerator) + "/" + fmt_int(x.denominator)

# ---------------------------------------------------------------- repair.tex window (lines 64-68, 166)
def ceil_sqrt(n):
    s = math.isqrt(n)
    return s if s * s == n else s + 1

def r_of(m):                       # least r with 2^r >= 2m
    return (2 * m - 1).bit_length()

def window(m):
    r = r_of(m)
    mu = Fraction(m, 2)                       # m(l-1)/2
    B = ceil_sqrt(2 * m * r)                  # (l-1) ceil(sqrt(2mr))
    u = math.floor(mu - B)
    v = math.ceil(mu + B)
    D = v - u
    b = 1
    while b < max(2, D):
        b *= 2
    return r, mu, B, u, v, D, b

_tail_cache = {}
def tail_exact(m, u, v):
    """Pr_beta[c not in [u,v]], c ~ Bin(m,1/2) (repair.tex 50-56). Window is symmetric (u+v=m) for odd m."""
    key = (m, u, v)
    if key in _tail_cache:
        return _tail_cache[key]
    assert u + v == m
    tot = 0
    c_ = 1
    for c in range(0, min(u, m + 1)):
        if c > 0:
            c_ = c_ * (m - c + 1) // c
        tot += c_
    res = Fraction(2 * tot, 2**m)
    _tail_cache[key] = res
    return res

def tau(m, u, v, rule=None):
    """Repair fraction s_rep/W under PREREG F3."""
    if rule is None:
        rule = "exact_tail" if m <= TAIL_EXACT_MAX else "paper_bound"
    if rule == "exact_tail":
        return tail_exact(m, u, v), rule
    return Fraction(1, 2 * m**3), rule

# ---------------------------------------------------------------- kernel.tex rank of Gamma (lines 115-130)
def d_rank_formula(L, q):
    return L * (q - 2) + 2

def d_rank_brute(L, q):
    import itertools
    labels = list(itertools.product(range(q), repeat=L))
    rows = []
    for x in labels:
        bits = 0
        for i, y in enumerate(labels):
            dist = sum(1 for a, c in zip(x, y) if a != c)
            if (1 - dist) % 2:          # Gamma = 1 - Delta^{l-1} in F_2
                bits |= 1 << i
        rows.append(bits)
    rank = 0
    piv = {}
    for rw in rows:
        while rw:
            hb = rw.bit_length() - 1
            if hb in piv:
                rw ^= piv[hb]
            else:
                piv[hb] = rw
                rank += 1
                break
    return rank

# ---------------------------------------------------------------- calls per row
def calls_i(m, b, t):
    A = 2 * m
    return 4 * b + 4 * t * A, A                         # (l+2)b + 4 (s/W) A

def stage_ii(m, L, e):
    q = 2**e
    D = d_rank_formula(L, q)
    t = L // 2
    return D * ((1 + e)**L + Fraction(m, 2**(e * (L - t)))), D

def calls_ii(m, L, e, b, t):
    st, D = stage_ii(m, L, e)
    A = 2 * (m + D - 1)
    return 4 * b * st + 4 * t * A, A, D

def s_min_of(calls, A, m):
    """least s >= 0 with calls*pad(s) < A, pad = 2^max(0, m-s); None if calls >= A."""
    if calls >= A:
        return None
    ep = 0
    while (2**(ep + 1)) * calls < A:
        ep += 1
    return max(0, m - ep)

# ---------------------------------------------------------------- predictor monomial count (repair.tex 81-111, 128-168)
def gbinom(x, i):
    """generalized binomial C(x, i) for integer x, i >= 0."""
    num = 1
    for j in range(i):
        num *= (x - j)
    return num // math.factorial(i)

def h_exact(m, u, D):
    """Number of monomials in the query variables q_j of P_beta (same for every beta),
    and number of monomials in the affine forms y_j = I_{j,1}."""
    N = min(D, m)
    # c_i = C(-u, i)
    c = [gbinom(-u, i) for i in range(D + 1)]
    a = []
    for n in range(N + 1):
        a.append(sum((-2)**hh * c[hh - n] for hh in range(n, D + 1)))
    hy = sum(math.comb(m, n) for n in range(N + 1) if a[n] != 0)
    hq = 0
    nonzero_t = []
    for tt in range(N + 1):
        G = 0
        bin_ = 1  # C(m-tt, n-tt) for n = tt
        for n in range(tt, N + 1):
            if n > tt:
                bin_ = bin_ * (m - n + 1) // (n - tt)
            G += a[n] * (2**(N - n)) * bin_
        if G != 0:
            hq += math.comb(m, tt)
            nonzero_t.append(tt)
    return hq, hy, nonzero_t

def ln_gamma_dec(z):
    """ln Gamma(z) for integer z >= 1000, Decimal Stirling series."""
    z = Decimal(z)
    pi = Decimal("3.14159265358979323846264338327950288419716939937510582097494459230781640628620899")
    s = (z - Decimal("0.5")) * z.ln() - z + (2 * pi).ln() / 2
    B2 = [Fraction(1, 6), Fraction(-1, 30), Fraction(1, 42), Fraction(-1, 30), Fraction(5, 66)]
    zp = z
    for k, Bk in enumerate(B2, start=1):
        s += (Decimal(Bk.numerator) / Decimal(Bk.denominator)) / (Decimal(2 * k * (2 * k - 1)) * zp)
        zp *= z * z
    return s

def log2_h_bound(m, D):
    """log2 of sum_{i<=D} C(m, i). Exact when feasible, else Stirling with tail factor."""
    if D >= m:
        return Decimal(m), 2**m
    if m <= 2**21:
        tot = 0
        c_ = 1
        for i in range(D + 1):
            if i > 0:
                c_ = c_ * (m - i + 1) // i
            tot += c_
        return log2_int(tot), tot
    lnC = ln_gamma_dec(m + 1) - ln_gamma_dec(D + 1) - ln_gamma_dec(m - D + 1)
    rho = Decimal(D) / Decimal(m - D + 1)
    # sum = C(m,D) * S with 1 <= S <= 1/(1-rho); take the upper value (difference is below 1e-30 relative here)
    lnS = -(1 - rho).ln()
    return (lnC + lnS) / Decimal(2).ln(), None

# ---------------------------------------------------------------- per-set table
def per_set():
    out = []
    flips = []
    for idx, (m, L, q) in enumerate(SETS, start=1):
        e = q.bit_length() - 1
        assert q == 2**e
        r, mu, B, u, v, D, b = window(m)
        t, rule = tau(m, u, v)
        ci, Ai = calls_i(m, b, t)
        cii, Aii, Dr = calls_ii(m, L, e, b, t)
        win_i, win_ii = ci < Ai, cii < Aii
        # F3 sensitivity: wins under tau = 0 and tau = paper bound
        for tt in (Fraction(0), Fraction(1, 2 * m**3)):
            if (calls_i(m, b, tt)[0] < Ai) != win_i or (calls_ii(m, L, e, b, tt)[0] < Aii) != win_ii:
                flips.append(idx)
        if D <= 2000:
            hq, hy, nz = h_exact(m, u, D)
            h, hflag = hq, True
            l2l2 = log2_int(m + h * (b.bit_length() - 1))
            hstr = fmt_int(h)
        else:
            l2h, hint = log2_h_bound(m, D)
            hflag = False
            hy = None
            if hint is not None:
                l2l2 = log2_int(m + hint * (b.bit_length() - 1))
                hstr = fmt_int(hint)
            else:
                l2l2 = l2h + log2_int(b.bit_length() - 1)   # m negligible against h log2 b
                hstr = "log2:" + sig(l2h, 9)
        rec = {"id": idx, "m": fmt_int(m), "L": L, "q": fmt_int(q), "r": r, "mu": fmt_frac(mu),
               "B": str(B), "u": str(u), "v": str(v), "D_pred": str(D), "b": str(b),
               "stages": str(4 * b), "D_rank": fmt_int(Dr), "A_i": fmt_int(Ai), "A_ii": fmt_int(Aii),
               "log2_W_floor": fmt_int(m), "s_rep_frac": sig(t, 9), "s_rep_rule": rule,
               "h": hstr, "h_exact": hflag, "log2log2_W_paper": sig(l2l2, 9),
               "calls_i": sig(ci, 12), "calls_ii": sig(cii, 12), "win_i": win_i, "win_ii": win_ii,
               "k_i": fmt_int(Ai + m) if win_i else None, "k_ii": fmt_int(Aii + m) if win_ii else None}
        extra = {"id": idx, "calls_i_exact": fmt_frac(ci), "calls_ii_exact": fmt_frac(cii),
                 "s_rep_exact": fmt_frac(t),
                 "kmin_i_any_s": fmt_int(Ai + s_min_of(ci, Ai, m)) if win_i else None,
                 "kmin_ii_any_s": fmt_int(Aii + s_min_of(cii, Aii, m)) if win_ii else None,
                 "h_affine_basis": fmt_int(hy) if hy is not None else None}
        out.append((rec, extra))
        print("set", idx, "done", time.strftime("%X"), file=sys.stderr, flush=True)
    return out, flips

# ---------------------------------------------------------------- global search, mode (i)
def global_i(MMAX=10**6):
    # tau >= 0, so calls >= 4b; win needs 4b < 2m (necessary, tau = 0)
    cands = []
    for m in range(3, MMAX + 1, 2):
        r, mu, B, u, v, D, b = window(m)
        if 4 * b < 2 * m:
            cands.append(m)
    best = None
    m0 = cands[0]
    for m in cands:
        # k >= A + m - e' with e' < log2(A) = log2(2m): skip once impossible
        if best is not None and 3 * m - (2 * m).bit_length() > best[0]:
            break
        r, mu, B, u, v, D, b = window(m)
        t, rule = tau(m, u, v)
        ci, A = calls_i(m, b, t)
        s = s_min_of(ci, A, m)
        if s is None:
            continue
        k = A + s
        if best is None or k < best[0]:
            best = (k, m, ci, A, s)
    return best, m0, len(cands)

# ---------------------------------------------------------------- global search, mode (ii)
def intervals(MMAX_EXP=400):
    """List of (lo, hi, r, b): maximal m-ranges with constant r and b, m in [3, 2^MMAX_EXP]."""
    res = []
    for r in range(3, MMAX_EXP + 2):
        lo, hi = 2**(r - 2) + 1, 2**(r - 1)
        lo = max(lo, 3)
        hi = min(hi, 2**MMAX_EXP)
        if lo > hi:
            continue
        cur = lo
        bb = 4
        while cur <= hi:
            Mb = (bb // 2 - 1)**2 // (2 * r)          # D <= bb  <=>  m <= Mb
            if Mb >= cur:
                top = min(Mb, hi)
                res.append((cur, top, r, bb))
                cur = top + 1
            bb *= 2
    return res

def check_ii(m, L, e):
    r, mu, B, u, v, D, b = window(m)
    t, rule = tau(m, u, v)
    c, A, Dr = calls_ii(m, L, e, b, t)
    s = s_min_of(c, A, m)
    return (None if s is None else A + s), c, A, Dr, b

def global_ii(MMAX_EXP=400, verbose=True):
    IV = intervals(MMAX_EXP)
    # spot-check the b-interval identity
    for (lo, hi, r, bb) in IV[:60] + IV[-40:]:
        for mm in (lo if lo % 2 else lo + 1, hi if hi % 2 else hi - 1):
            if lo <= mm <= hi:      # odd m only: D_pred = 2B + 1 there
                assert window(mm)[6] == bb and r_of(mm) == r, (mm, bb)
    first = {}
    nsmall = 0
    for L in range(2, 65):
        t = L // 2
        for e in range(1, 257):
            D = d_rank_formula(L, 2**e)
            X = (1 + e)**L
            N = 2**(e * (L - t))
            # necessary: slope 2N - 4bD > 0 with b >= 4, and 4bDX < A <= 2(2^MMAX + D)
            if 2 * N <= 16 * D or 64 * D * X >= 2 * (2**MMAX_EXP + D):
                continue
            for (lo, hi, r, bb) in IV:
                slope = 2 * N - 4 * bb * D
                if slope <= 0:
                    continue
                R = 4 * bb * D * X * N - 2 * N * (D - 1)
                m0 = max(lo, R // slope + 1)
                if m0 % 2 == 0:
                    m0 += 1
                found = None
                while m0 <= hi:
                    if m0 <= TAIL_EXACT_MAX:
                        nsmall += 1
                    k, c, A, Dr, b = check_ii(m0, L, e)
                    if k is not None:
                        found = m0
                        break
                    m0 += 2
                if found is not None:
                    first[(L, e)] = found
                    break
    # k at the first winning m of each pair, then exhaustive windows
    best = None
    for (L, e), m in first.items():
        k = check_ii(m, L, e)[0]
        if best is None or k < best[0]:
            best = (k, m, L, e)
    kbest = best[0]
    ties = []
    checked = 0
    for (L, e), m in first.items():
        D = d_rank_formula(L, 2**e)
        mhi = (kbest + 404 - 2 * D) // 3
        mm = m
        while mm <= mhi:
            k = check_ii(mm, L, e)[0]
            checked += 1
            if k is not None:
                if k < best[0]:
                    best = (k, mm, L, e)
                    ties = []
                if k == best[0]:
                    ties.append((mm, L, e))
            mm += 2
    ties = sorted(set(ties))
    return best, ties, first, nsmall, checked

# ---------------------------------------------------------------- ratio grids
def ratio_i_at(k):
    best = None
    for m in range(3, k // 2 + 1, 2):
        r, mu, B, u, v, D, b = window(m)
        t, rule = tau(m, u, v)
        ci, A = calls_i(m, b, t)
        for f in range(1, k // A + 1):
            s = k - A * f
            pad = 2**max(0, m - s)
            cost = ci * pad * f + s
            if best is None or cost < best[0]:
                best = (cost, m, f, s)
    return Fraction(best[0], k), best

def ratio_ii_small(k):
    """Brute force: all templates with A <= k, all f, s."""
    best = None
    for m in range(3, k // 2 + 1, 2):
        r, mu, B, u, v, Dp, b = window(m)
        t, rule = tau(m, u, v)
        for L in range(2, 65):
            for e in range(1, 257):
                D = d_rank_formula(L, 2**e)
                A = 2 * (m + D - 1)
                if A > k:
                    break
                c = calls_ii(m, L, e, b, t)[0]
                for f in range(1, k // A + 1):
                    s = k - A * f
                    cost = c * 2**max(0, m - s) * f + s
                    if best is None or cost < best[0]:
                        best = (cost, m, L, e, f, s)
    return Fraction(best[0], k), best

def h_of(m, L, e):
    r, mu, B, u, v, Dp, b = window(m)
    t, rule = tau(m, u, v)
    c, A, Dr = calls_ii(m, L, e, b, t)
    return c - A

def prep_ratio_ii(IV, HCAP, MSMALL=4001):
    """Pairs (L, e) whose h = calls - A can be <= HCAP somewhere on 3 <= m <= 2^199. The tau = 0 value
    h0 is affine in m on each (r, b) interval, so its minimum there is at an endpoint. Pairs with
    16 D X > 2^201 have h0 > 2^200 everywhere and are dropped. Exact h is then stored at every odd
    m <= MSMALL (only if the small-m lower bound allows h <= HCAP) and at every odd interval end."""
    keep = []
    for L in range(2, 65):
        t = L // 2
        for e in range(1, 257):
            D = d_rank_formula(L, 2**e)
            if 2 * (3 + D - 1) > 2**200:
                break
            X = (1 + e)**L
            if 16 * D * X > 2**201:
                continue
            E = e * (L - t)
            Xf, Df = float(X), float(D)
            lowmin = lowsmall = float("inf")
            ends = []
            for (lo, hi, r, bb) in IV:
                if lo > 2**199:
                    break
                for mm in (lo, min(hi, 2**199)):
                    h0 = 4 * bb * Df * (Xf + math.ldexp(float(mm), -E)) - 2 * mm - 2 * Df + 2
                    lowmin = min(lowmin, h0)
                    if lo <= MSMALL:
                        lowsmall = min(lowsmall, h0)
                    mo = mm if mm % 2 else (mm + 1 if mm == lo else mm - 1)
                    if lo <= mo <= hi and mo > MSMALL:
                        ends.append(mo)
            if lowmin <= HCAP + 1:
                pts = list(range(3, MSMALL + 1, 2)) if lowsmall <= HCAP + 1 else []
                pts = sorted(set(pts + ends))
                keep.append((L, e, D, [(mm, h_of(mm, L, e)) for mm in pts], lowmin))
    return keep

def ratio_ii_below(k, keep):
    """k below the mode (ii) crossover: no template wins, so cost - k = f (calls pad - A) >= 0 and the
    minimum is at f = 1, s = k - A >= m (pad 1) whenever a template fits that way (argument in NOTES).
    h = calls - A is affine on each (r, b) interval apart from the tau term, so candidates are the
    stored points with m <= mmax(k) and the truncation point mmax(k)."""
    best = None
    for (L, e, D, pts, lowmin) in keep:
        mmax = (k - 2 * D + 2) // 3
        if mmax < 3:
            continue
        if mmax % 2 == 0:
            mmax -= 1
        cand = [(hv, mm) for (mm, hv) in pts if mm <= mmax]
        cand.append((h_of(mmax, L, e), mmax))
        hv, mm = min(cand)
        if best is None or hv < best[0]:
            best = (hv, mm, L, e)
    return 1 + best[0] / k, best

def exact_cost_ii(m, L, e, f, k):
    r, mu, B, u, v, Dp, b = window(m)
    t, rule = tau(m, u, v)
    c, A, Dr = calls_ii(m, L, e, b, t)
    s = k - A * f
    if s < 0:
        return None
    return c * 2**max(0, m - s) * f + s

def ratio_ii_win(k, first, IV):
    """k at or above the mode (ii) crossover. Only winning templates give cost < k. For a pair (L, e)
    and an (r, b) interval, with pad level j (s >= m - j, pad <= 2^j), cost = k - f g_j(m) with
    g_j = A - 2^j calls0 affine in m (tau term negligible and re-added exactly), and the constraint
    m <= M_f = (k + j - f(2D-2)) / (2f+1). For fixed f the best m is min(hi, M_f); we evaluate f at the
    ends of its range, near the continuous optimum and on a geometric grid. Intervals are processed in
    order of a gain upper bound (k / A(lo)) g_0(hi) and the search stops when the bound cannot win."""
    items = []
    for (L, e), m1 in first.items():
        if 3 * m1 > k:
            continue
        D = d_rank_formula(L, 2**e)
        X = (1 + e)**L
        N = 2**(e * (L - L // 2))
        for (lo, hi, r, bb) in IV:
            if hi < m1 or 3 * lo > k:
                continue
            hi2 = min(hi, k // 3)
            g0hi = 2 * hi2 + 2 * D - 2 - 4 * bb * D * (X + Fraction(hi2, N))
            if g0hi <= 0:
                continue
            ub = Fraction(k, 2 * lo + 2 * D - 2) * g0hi
            items.append((ub, L, e, D, X, N, lo, hi2, bb))
    items.sort(key=lambda z: -z[0])
    best = (k, None)
    nev = 0
    for (ub, L, e, D, X, N, lo, hi, bb) in items:
        if k - ub >= best[0]:
            break
        c2 = 2 * D - 2
        j = 0
        while True:
            P = 2**j
            alpha = 2 - Fraction(P * 4 * bb * D, N)
            beta = c2 - P * 4 * bb * D * X
            if alpha * hi + beta <= 0:
                break
            f_a = max(1, (k + j - hi) // (2 * hi + c2))
            f_lo = (k + j - lo) // (2 * lo + c2)
            fs = {f_a - 1, f_a, f_a + 1, f_a + 2, f_lo - 1, f_lo}
            den = 2 * alpha * c2 - 4 * beta
            if den > 0:
                fst = int(math.sqrt(float(alpha * k / den)))
                fs.update(fst + d for d in range(-3, 4))
            g = f_a
            while g < f_lo:
                fs.add(g)
                g = int(g * 1.25) + 1
            for f in fs:
                if f < 1 or f > f_lo:
                    continue
                Mf = (k + j - f * c2) // (2 * f + 1)
                m = min(hi, Mf)
                if m % 2 == 0:
                    m -= 1
                if m < max(lo, 3):
                    continue
                cost = exact_cost_ii(m, L, e, f, k)
                nev += 1
                if cost is not None and cost < best[0]:
                    best = (cost, (m, L, e, f, k - (2 * (m + D - 1)) * f))
            j += 1
    return Fraction(best[0], k), best, nev


# ---------------------------------------------------------------- alternative: s_rep = 0 => P alone gives F
def alt_s0():
    """repair.tex line 199: if s = 0 the predictor P already gives F, one application = b stages
    (instead of (l+2) b). Under the exact-tail rule s_rep = 0 exactly when u <= 0 (window covers 0..m)."""
    zero_m = [m for m in range(3, 10**4, 2) if window(m)[3] <= 0]
    assert all(window(m)[3] > 0 for m in range(max(zero_m) + 2, 10**4, 2))
    best_i = None
    for m in zero_m:
        r, mu, B, u, v, D, b = window(m)
        A = 2 * m
        s = s_min_of(Fraction(b), A, m)
        if s is not None and (best_i is None or A + s < best_i[0]):
            best_i = (A + s, m)
    best_ii = None
    for m in zero_m:
        r, mu, B, u, v, D, b = window(m)
        for L in range(2, 65):
            for e in range(1, 257):
                st, Dr = stage_ii(m, L, e)
                A = 2 * (m + Dr - 1)
                s = s_min_of(b * st, A, m)
                if s is not None and (best_ii is None or A + s < best_ii[0]):
                    best_ii = (A + s, m, L, e)
    per = []
    for idx, (m, L, q) in enumerate(SETS, start=1):
        r, mu, B, u, v, D, b = window(m)
        if u <= 0:
            e = q.bit_length() - 1
            st, Dr = stage_ii(m, L, e)
            Ai, Aii = 2 * m, 2 * (m + Dr - 1)
            per.append({"id": idx, "calls_i_alt": str(b), "win_i_alt": b < Ai,
                        "k_i_alt": str(Ai + m) if b < Ai else None,
                        "calls_ii_alt": sig(b * st, 12), "win_ii_alt": b * st < Aii})
    return {"max_m_with_zero_tail": max(zero_m), "global_i_alt": best_i, "global_ii_alt_small_m": best_ii,
            "per_set_alt": per}

def main():
    T0 = time.time()
    # D_rank formula check against brute force
    drchk = []
    for (L, q) in [(2, 2), (3, 2), (4, 2), (2, 4), (3, 4), (4, 4), (2, 8), (3, 8), (2, 16)]:
        bf = d_rank_brute(L, q)
        drchk.append((L, q, bf, d_rank_formula(L, q)))
        assert bf == d_rank_formula(L, q), (L, q, bf)
    print("D_rank check", drchk, file=sys.stderr, flush=True)
    # tail check by direct summation for small m
    for m in (3, 5, 33, 129, 513):
        r, mu, B, u, v, D, b = window(m)
        direct = Fraction(sum(math.comb(m, c) for c in range(m + 1) if c < u or c > v), 2**m)
        assert direct == tail_exact(m, u, v), m

    sets, flips = per_set()
    print("sets done", round(time.time() - T0), file=sys.stderr, flush=True)
    gi, gi_m0, gi_n = global_i()
    print("global i", gi[:2], gi_m0, file=sys.stderr, flush=True)
    gii, ties, first, nsmall, checked = global_ii()
    print("global ii", gii, ties, len(first), nsmall, checked, round(time.time() - T0), file=sys.stderr, flush=True)

    # ratio grids
    rg_i = {}
    for j in range(3, 13):
        rat, info = ratio_i_at(2**j)
        rg_i[str(j)] = sig(rat, 6)
    rat_ci, info_ci = ratio_i_at(gi[0])
    print("ratio i done", round(time.time() - T0), file=sys.stderr, flush=True)

    IV = intervals(400)
    h_m3 = h_of(3, 2, 1)
    keep = prep_ratio_ii(IV, h_m3)
    print("ratio ii pairs kept", len(keep), round(time.time() - T0), file=sys.stderr, flush=True)
    kst = gii[0]
    rg_ii = {}
    rg_ii_info = {}
    for j in range(3, 201):
        k = 2**j
        if j <= 7:
            rat, info = ratio_ii_small(k)
        elif k < kst:
            rat, info = ratio_ii_below(k, keep)
            # templates with s < m at k >= 256 have cost - k >= 2 calls - A >= calls > h_m3 (NOTES)
        else:
            rat, info, nev = ratio_ii_win(k, first, IV)
            info = list(info[1]) + ["n_eval=%d" % nev]
        rg_ii[str(j)] = sig(rat, 6)
        rg_ii_info[str(j)] = [sig(x, 12) if isinstance(x, Fraction) else str(x) for x in info]
        if j % 10 == 0:
            print("ratio ii j", j, rg_ii[str(j)], round(time.time() - T0), file=sys.stderr, flush=True)
    # at the mode (ii) crossover: winners all have A + s_min = k*, f = 1, s = s_min
    bestc = None
    for (mm, L, e) in ties:
        k, c, A, Dr, b = check_ii(mm, L, e)
        s = kst - A
        cost = c * 2**max(0, mm - s) + s
        if bestc is None or cost < bestc:
            bestc = cost
    rat_cii = Fraction(bestc) / kst
    rat_cii_b, info_cii_b, nev = ratio_ii_win(kst, first, IV)
    assert rat_cii_b == rat_cii, (rat_cii, rat_cii_b)

    results = {
        "sets": [s for s, x in sets],
        "global": {"i": {"k": fmt_int(gi[0]), "m": fmt_int(gi[1]), "L": None, "q": None},
                   "ii": {"k": fmt_int(gii[0]), "m": fmt_int(gii[1]), "L": gii[2], "q": fmt_int(2**gii[3])}},
        "ratio_grid": {"i": rg_i, "ii": rg_ii, "at_crossover": {"i": sig(rat_ci, 6), "ii": sig(rat_cii, 6)}},
    }
    with open(OUT + "results.json", "w") as fh:
        json.dump(results, fh, indent=1)
    aux = {"per_set_extra": [x for s, x in sets], "tau_rule_flips_win_in_sets": flips,
           "global_i": {"k": gi[0], "m": gi[1], "calls": sig(gi[2], 15), "A": gi[3], "s": gi[4],
                        "least_m_with_4b_lt_2m": gi_m0, "n_tau0_candidates": gi_n},
           "global_ii": {"k": fmt_int(gii[0]), "m": fmt_int(gii[1]), "L": gii[2], "e": gii[3],
                         "ties": [[fmt_int(a), b, c] for a, b, c in ties],
                         "first_winning_m_per_pair": {"%d,%d" % key: fmt_int(v) for key, v in sorted(first.items())},
                         "n_checks_m_le_1e5": nsmall, "n_window_checks": checked},
           "ratio_i_crossover_argmin": [str(x) if not isinstance(x, Fraction) else sig(x, 12) for x in info_ci],
           "ratio_ii_argmins": rg_ii_info,
           "D_rank_bruteforce": drchk,
           "alt_s0": alt_s0(),
           "runtime_s": round(time.time() - T0)}
    with open(OUT + "aux.json", "w") as fh:
        json.dump(aux, fh, indent=1)
    print("done", round(time.time() - T0), file=sys.stderr)

if __name__ == "__main__":
    main()
