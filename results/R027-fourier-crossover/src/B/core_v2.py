"""QC29 calculator B, round 2 (PREREG_v2) formula changes. Imports the unchanged round 1 code from core.py."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction
from decimal import Decimal, getcontext
from core import window, drank, stage_cost_ii, L_RADIX, log2_int


def n_stages(w, tail):
    """V2-2: b stages when s_rep = 0 (repair.tex:199), (l+2) b otherwise (repair.tex:257-259)."""
    return w['b'] if tail == 0 else (L_RADIX + 2) * w['b']


def conv(tail, A):
    """F5 with V2-2: 4 s_rep conversions of 2d = A calls each, only when s_rep > 0 (kernel.tex:264-265)."""
    return 0 if tail == 0 else 4 * tail * A


def calls_i_v2(m, w, tail):
    """V2-1: a pencil stage costs 2D calls per row with D = 1 (kernel.tex:195-200), A = 2m."""
    A = 2 * m
    return n_stages(w, tail) * 2 + conv(tail, A), A


def calls_ii_v2(m, L, e, w, tail):
    D = drank(L, 1 << e)
    A = 2 * (m + D - 1)
    return n_stages(w, tail) * stage_cost_ii(m, L, e, D) + conv(tail, A), A, D


def log2log2_paper_v2(m, w, hval, hlog2):
    """V2-3: log2(log2 W_paper), log2 W_paper = m + h log2 b (repair.tex:128-136, :166-170)."""
    getcontext().prec = 60
    lb = w['b'].bit_length() - 1
    if hval is not None:
        return log2_int(m + hval * lb)          # log2_int already returns log2
    # h given as log2 of the bound; log2(m + 2^hlog2 * lb), m negligible when hlog2 is large
    l2 = hlog2 + Decimal(lb).ln() / Decimal(2).ln()
    if l2 < 400:
        x = Decimal(2) ** l2 + m
        return x.ln() / Decimal(2).ln()
    return l2
