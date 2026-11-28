"""QC29 calculator B, core formulas (radix l = 2). Standard library only.

Citations refer to the TeX fetched into src/ (commit 92b516ef).
"""
from fractions import Fraction
from math import isqrt, comb
from decimal import Decimal, getcontext

L_RADIX = 2
TAIL_EXACT_MAX = 10**5


def ceil_sqrt(n):
    s = isqrt(n)
    return s if s * s == n else s + 1


def r_of(m):
    # repair.tex:64  least integer r with 2^r >= 2m
    r = 0
    while (1 << r) < 2 * m:
        r += 1
    return r


def window(m):
    """repair.tex:64-68 and :77 and :166 at l = 2, m odd."""
    r = r_of(m)
    mu = Fraction(m * (L_RADIX - 1), 2)                     # repair.tex:66
    B = (L_RADIX - 1) * ceil_sqrt(2 * m * r)                 # repair.tex:66
    u = (mu - B).__floor__()                                  # repair.tex:67
    v = (mu + B).__ceil__()                                   # repair.tex:67
    D = v - u                                                 # repair.tex:77
    t = max(2, D)                                             # repair.tex:166
    b = 1
    while b < t:
        b *= L_RADIX
    return dict(r=r, mu=mu, B=B, u=u, v=v, D=D, b=b, stages=(L_RADIX + 2) * b)


def drank(L, q):
    """F_2 rank of Gamma(v,w) = 1 - Delta(v,w) on {0..q-1}^L (kernel.tex:117-121).
    Closed form L(q-2)+2 for q even, derived in NOTES.md and checked by brute force."""
    return L * (q - 2) + 2


def drank_brute(L, q):
    import itertools
    V = list(itertools.product(range(q), repeat=L))
    rows = []
    for x in V:
        bits = 0
        for i, y in enumerate(V):
            dist = sum(1 for a, c in zip(x, y) if a != c)
            if (1 + dist) % 2 == 1:        # 1 - Delta = 1 + Delta in F_2
                bits |= 1 << i
        rows.append(bits)
    rank = 0
    piv = {}
    for row in rows:
        while row:
            hb = row.bit_length() - 1
            if hb in piv:
                row ^= piv[hb]
            else:
                piv[hb] = row
                rank += 1
                break
    return rank


def tail_sum(m, u):
    """S = sum_{c<u} C(m,c); the window is symmetric so outside count = 2S."""
    if u <= 0:
        return 0
    S = 0
    c = 1
    for i in range(u):
        S += c
        c = c * (m - i) // (i + 1)
    return S


def srep_frac(m, w=None, rule=None):
    """F3: exact binomial tail for m <= 1e5, else paper bound 1/(2m^3) (repair.tex:71-76)."""
    if w is None:
        w = window(m)
    if rule is None:
        rule = 'exact_tail' if m <= TAIL_EXACT_MAX else 'paper_bound'
    if rule == 'exact_tail':
        return Fraction(2 * tail_sum(m, w['u']), 1 << m), rule
    if rule == 'zero':
        return Fraction(0), rule
    return Fraction(1, 2 * m ** 3), rule


def stage_cost_ii(m, L, e, D):
    """kernel.tex:262 with C = 1, log base 2, t = floor(L/l) (kernel.tex:135)."""
    t = L // L_RADIX
    return D * (Fraction((1 + e) ** L) + Fraction(m, 1 << (e * (L - t))))


def calls_i(m, w, tail):
    A = 2 * m
    return (L_RADIX + 2) * w['b'] + 4 * tail * A, A


def calls_ii(m, L, e, w, tail):
    D = drank(L, 1 << e)
    A = 2 * (m + D - 1)                                       # kernel.tex:51, :280
    return (L_RADIX + 2) * w['b'] * stage_cost_ii(m, L, e, D) + 4 * tail * A, A, D


# ---------- predictor monomial count h (repair.tex:81-111, :128-136, :166-168) ----------

def gen_binom(x, n):
    num = 1
    for i in range(n):
        num *= (x - i)
    from math import factorial
    return num // factorial(n)


def h_exact(m, w):
    """Number of q-monomials with nonzero coefficient in P_beta (independent of beta).
    P_beta ~ sum_i gamma_i e_i(I_1..I_m), gamma_i = sum_{h=i}^{D} (-2)^h C(-u, h-i),
    I_j = (1 - sigma_j q_j)/2.  Degree-n q-coefficient (up to sign):
    delta_n = sum_{i=n}^{min(D,m)} gamma_i 2^{-i} C(m-n, i-n).
    Returns (h_q, h_I, zero_degrees_q, zero_degrees_I)."""
    D, u = w['D'], w['u']
    top = min(D, m)
    # c_n = C(-u, n)
    c = [1]
    for n in range(1, D + 1):
        c.append(c[-1] * (-u - n + 1) // n)  # exact: C(x,n) = C(x,n-1)(x-n+1)/n
    # check exactness of recurrence (division exact for generalized binomials)
    gamma = []
    for i in range(top + 1):
        g = 0
        p = (-2) ** i
        for hh in range(i, D + 1):
            g += p * c[hh - i]
            p *= -2
        gamma.append(g)
    zq, zI = [], []
    hq = hI = 0
    for n in range(top + 1):
        if gamma[n] == 0:
            zI.append(n)
        else:
            hI += comb(m, n)
        s = 0
        bin_ = 1  # C(m-n, i-n) starting at i = n
        for i in range(n, top + 1):
            s += gamma[i] * (1 << (top - i)) * bin_
            bin_ = bin_ * (m - n - (i - n)) // (i - n + 1)
        if s == 0:
            zq.append(n)
        else:
            hq += comb(m, n)
    return hq, hI, zq, zI


def log2_int(n, digits=9):
    """log2 of a positive integer to many digits."""
    getcontext().prec = 60
    bl = n.bit_length()
    if bl <= 200:
        return Decimal(n).ln() / Decimal(2).ln()
    shift = bl - 200
    top = n >> shift
    return Decimal(top).ln() / Decimal(2).ln() + shift


def lngamma1(z):
    """ln Gamma(z+1) = ln z! for big integer z via Stirling series in Decimal."""
    getcontext().prec = 140
    z = Decimal(z)
    pi = Decimal('3.14159265358979323846264338327950288419716939937510582097494459230781640628620899862803482534211706798')
    s = z * z.ln() - z + (2 * pi * z).ln() / 2
    # Bernoulli terms B_{2k}/(2k(2k-1) z^{2k-1})
    B = [Fraction(1, 6), Fraction(-1, 30), Fraction(1, 42), Fraction(-1, 30), Fraction(5, 66)]
    for k, Bk in enumerate(B, start=1):
        s += Decimal(Bk.numerator) / Decimal(Bk.denominator) / (2 * k * (2 * k - 1)) / z ** (2 * k - 1)
    return s


def log2_hbound(m, D):
    """log2 of sum_{i<=D} C(m,i), D << m/2."""
    D = min(D, m)
    if D <= 20000 and m.bit_length() < 64:
        S = 0
        cc = 1
        for i in range(D + 1):
            S += cc
            cc = cc * (m - i) // (i + 1)
        return log2_int(S), S
    getcontext().prec = 140
    lnC = lngamma1(m) - lngamma1(D) - lngamma1(m - D)
    # sum_{j>=0} prod_{l<j} (D-l)/(m-D+l+1)
    corr = Decimal(1)
    term = Decimal(1)
    for j in range(1, 200):
        term = term * Decimal(D - j + 1) / Decimal(m - D + j)
        corr += term
        if term < Decimal(10) ** -60:
            break
    val = (lnC + corr.ln()) / Decimal(2).ln()
    return val, None


def fmt_int(n):
    if abs(n).bit_length() <= 400:
        s = str(n)
        if len(s.lstrip('-')) <= 120:
            return s
    getcontext().prec = 60
    return 'log2:' + trim(format(log2_int(abs(n)), '.9g'))


def fmt_frac(x):
    x = Fraction(x)
    if x.denominator == 1:
        return fmt_int(x.numerator)
    return f"{x.numerator}/{x.denominator}"


def sig(x, n):
    """x (Fraction) to n significant digits, safe for huge numerators/denominators."""
    getcontext().prec = 80
    x = Fraction(x)
    if x == 0:
        return '0'
    p, q = abs(x.numerator), x.denominator
    a = 300 - (p.bit_length() - q.bit_length())      # scale so the quotient has ~300 bits
    if a >= 0:
        Q = (p << a) // q
    else:
        Q = p // (q << -a)
    d = Decimal(Q) * (Decimal(2) ** (-a))
    if x < 0:
        d = -d
    return trim(format(d, f'.{n}g'))


def trim(s):
    """Drop trailing zeros of the mantissa, as Python float '.Ng' formatting does."""
    if 'e' in s or 'E' in s:
        mant, ex = s.lower().split('e')
        if '.' in mant:
            mant = mant.rstrip('0').rstrip('.')
        return mant + 'e' + ex
    if '.' in s:
        s = s.rstrip('0').rstrip('.')
    return s
