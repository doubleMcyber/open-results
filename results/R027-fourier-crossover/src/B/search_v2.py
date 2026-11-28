"""Round 2 global searches. Mode (ii) for m with s_rep > 0 is unchanged from round 1 (search.mode_ii);
the s_rep = 0 region (u <= 0, m <= 69) is checked separately here."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction
from core import window, srep_frac, drank
from core_v2 import calls_i_v2, calls_ii_v2


def zero_tail_ms(mmax=10**5):
    return [m for m in range(3, mmax + 1, 2) if window(m)['u'] <= 0]


def mode_i_v2(mmax=10**6):
    """Least k = 3m - j over odd m <= mmax, pad 2^j. Win iff calls * 2^j < 2m.
    s_rep = 0 (u <= 0): calls = 2b, win iff b 2^j < m.  s_rep > 0: calls = 8b + 8 m tail;
    win iff b 2^(j+2) < m (the tail cannot change it, NOTES.md Round 2)."""
    best, first = None, None
    for m in range(3, mmax + 1, 2):
        w = window(m)
        b = w['b']
        if w['u'] <= 0:
            ok = lambda j: (b << j) < m
        else:
            ok = lambda j: (b << (j + 2)) < m
        if not ok(0):
            continue
        if first is None:
            first = m
        j = 0
        while ok(j + 1):
            j += 1
        k = 3 * m - j
        if best is None or k < best[0]:
            best = (k, m, j)
        if best is not None and 3 * m - m.bit_length() > best[0]:
            break
    return best, first


def check_i_exact(m, j):
    w = window(m)
    t, _ = srep_frac(m, w)
    c, A = calls_i_v2(m, w, t)
    return c * (1 << j) < A


def zero_region_ii_wins(Lmax=64, emax=256):
    """Exact check of every template at every m with s_rep = 0 (b stages, no conversions). Returns wins found."""
    wins = []
    for m in zero_tail_ms(10**5):
        w = window(m)
        for e in range(1, emax + 1):
            for L in range(2, Lmax + 1):
                c, A, D = calls_ii_v2(m, L, e, w, Fraction(0))
                if c < A:
                    wins.append((m, L, e))
    return wins
