"""QC29 calculator B. Run: python3 -I calc.py  (writes results.json and extras.json).
Formulas and citations: NOTES.md. Library code in core.py, search.py, ratio.py."""
import sys, os, json, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from fractions import Fraction
from decimal import Decimal, getcontext
from core import (trim, window, drank, drank_brute, srep_frac, calls_i, calls_ii, h_exact, log2_int,
                  log2_hbound, fmt_int, fmt_frac, sig)
from search import mode_i, mode_ii, win_ii, b_at
from ratio import grid_i, grid_ii, exact_N

SETS = [(3, 2, 1), (5, 2, 1), (7, 2, 2), (9, 3, 1), (11, 3, 2), (33, 4, 2), (129, 4, 3), (511, 5, 3),
        (513, 5, 3), (1025, 6, 4), (4097, 6, 6), (65537, 7, 8), (2**20 + 1, 8, 10), (2**32 + 1, 9, 8),
        (2**64 + 1, 9, 13), (2**100 + 1, 9, 20), (2**150 + 1, 9, 30), (2**191 + 1, 9, 38),
        (2**200 + 1, 10, 40), (2**256 + 1, 12, 43)]   # (m, L, e) with q = 2^e


def log2log2_paper(m, w, hval, hlog2):
    """log2 log2 W_paper, W_paper = 2^m * b^h (PREREG F2; repair.tex:128-145, :166-170)."""
    getcontext().prec = 60
    lb = w['b'].bit_length() - 1                 # log2 b, b a power of two
    if hval is not None:
        X = m + hval * lb
        return log2_int(X).ln() / Decimal(2).ln()
    l2X = hlog2 + Decimal(lb).ln() / Decimal(2).ln()
    return l2X.ln() / Decimal(2).ln()


def one_set(idx, m, L, e):
    q = 1 << e
    w = window(m)
    tail, rule = srep_frac(m, w)
    ci, Ai = calls_i(m, w, tail)
    cii, Aii, D = calls_ii(m, L, e, w, tail)
    # h
    if w['D'] <= 2000:
        hq, hI, zq, zI = h_exact(m, w)
        hval, hlog2, hflag = hq, None, True
        h_alt = hI
    else:
        hlog2, S = log2_hbound(m, w['D'])
        hval, hflag = S, False
        h_alt = None
    l2l2 = log2log2_paper(m, w, hval, hlog2)
    win_i = ci < Ai
    win_ii = cii < Aii
    # does the tail rule change a win? compare with tail = 0 and tail = paper bound
    alt_wins = {}
    for tr in ('zero', 'paper_bound'):
        t2, _ = srep_frac(m, w, tr)
        alt_wins[tr] = (calls_i(m, w, t2)[0] < Ai, calls_ii(m, L, e, w, t2)[0] < Aii)
    rec = {
        "id": idx, "m": fmt_int(m), "L": L, "q": fmt_int(q), "r": w['r'], "mu": fmt_frac(w['mu']),
        "B": fmt_int(w['B']), "u": fmt_int(w['u']), "v": fmt_int(w['v']), "D_pred": fmt_int(w['D']),
        "b": fmt_int(w['b']), "stages": fmt_int(w['stages']), "D_rank": fmt_int(D),
        "A_i": fmt_int(Ai), "A_ii": fmt_int(Aii), "log2_W_floor": fmt_int(m),
        "s_rep_frac": sig(tail, 9), "s_rep_rule": rule,
        "h": fmt_int(hval) if hval is not None else 'log2:' + trim(format(hlog2, '.9g')),
        "h_exact": hflag, "log2log2_W_paper": trim(format(l2l2, '.9g')),
        "calls_i": sig(ci, 12), "calls_ii": sig(cii, 12),
        "win_i": win_i, "win_ii": win_ii,
        "k_i": fmt_int(Ai + m) if win_i else None,
        "k_ii": fmt_int(Aii + m) if win_ii else None,
    }
    def exact_str(x):
        x = Fraction(x)
        if x.denominator.bit_length() > 400 or abs(x.numerator).bit_length() > 400:
            return f"{sig(x, 30)} (exact rational too long; numerator {fmt_int(x.numerator)}, denominator {fmt_int(x.denominator)})"
        return fmt_frac(x)
    extra = {
        "id": idx, "calls_i_exact": exact_str(ci), "calls_ii_exact": exact_str(cii),
        "s_rep_frac_exact": exact_str(tail),
        "stage_cost_ii": exact_str(cii - 4 * tail * Aii) + " / stages",
        "win_with_tail_zero": alt_wins['zero'], "win_with_paper_bound": alt_wins['paper_bound'],
        "h_I_basis": fmt_int(h_alt) if h_alt is not None else None,
        "k_ii_alt_W_with_labels": fmt_int(Aii + m + L * e) if win_ii else None,
        "margin_i_A_minus_calls": sig(Ai - ci, 12), "margin_ii_A_minus_calls": sig(Aii - cii, 12),
    }
    return rec, extra


def main():
    t0 = time.time()
    log = open(os.path.join(HERE, 'run_log.txt'), 'w')
    # D_rank closed form check (kernel.tex:117-121)
    for L, q in [(2, 2), (3, 2), (6, 2), (2, 4), (3, 4), (4, 4), (2, 8), (3, 8), (2, 16), (2, 32)]:
        assert drank_brute(L, q) == drank(L, q), (L, q)
    print('drank check ok', time.time() - t0, file=log, flush=True)
    sets, extras = [], []
    for idx, (m, L, e) in enumerate(SETS, start=1):
        rec, ex = one_set(idx, m, L, e)
        sets.append(rec)
        extras.append(ex)
        print('set', idx, time.time() - t0, file=log, flush=True)
    # global
    (ki, mi, ji), first_i = mode_i(10**6)
    (kii, mii, Lii, eii, jii), alt, per = mode_ii('bound')
    (kz, mz, Lz, ez, jz), altz, _ = mode_ii('zero')
    print('global', time.time() - t0, file=log, flush=True)
    # ratio grid
    rg_i = {}
    for j in range(3, 13):
        N, m, f, s = grid_i(2 ** j)
        rg_i[str(j)] = (Fraction(N, 2 ** j), m, f, s)
    ks = [2 ** j for j in range(3, 201)]
    g = grid_ii(ks + [kii])
    rg_ii = {}
    for j in range(3, 201):
        k = 2 ** j
        _, (m, L, e, f) = g[k]
        rg_ii[str(j)] = (Fraction(exact_N('ii', k, m, f, L, e), k), m, L, e, f)
    Nc_i, mci, fci, sci = grid_i(ki)
    _, (mcc, Lcc, ecc, fcc) = g[kii]
    at_i = Fraction(Nc_i, ki)
    at_ii = Fraction(exact_N('ii', kii, mcc, fcc, Lcc, ecc), kii)
    print('grid', time.time() - t0, file=log, flush=True)

    results = {
        "sets": sets,
        "global": {"i": {"k": fmt_int(ki), "m": fmt_int(mi), "L": None, "q": None},
                   "ii": {"k": fmt_int(kii), "m": fmt_int(mii), "L": Lii, "q": fmt_int(1 << eii)}},
        "ratio_grid": {"i": {j: sig(v[0], 6) for j, v in rg_i.items()},
                       "ii": {j: sig(v[0], 6) for j, v in rg_ii.items()},
                       "at_crossover": {"i": sig(at_i, 6), "ii": sig(at_ii, 6)}},
    }
    json.dump(results, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
    ext = {
        "sets": extras,
        "global_detail": {
            "i": {"k": ki, "m": mi, "pad_bits_j": ji, "s": mi - ji, "f": 1, "first_winning_m": first_i},
            "ii": {"k": str(kii), "m": str(mii), "L": Lii, "e": eii, "pad_bits_j": jii, "s": str(mii - jii), "f": 1},
            "ii_tail_zero": {"k": str(kz), "m": str(mz), "L": Lz, "e": ez},
            "ii_alt_W_with_labels_2^m_q^L": {"k": str(alt[0]), "m": str(alt[1]), "L": alt[2], "e": alt[3]},
            "ii_per_template_least_k_found": {f"{L},{e}": {"m0": str(v[0]), "k": str(v[1][0])}
                                              for (L, e), v in per.items()},
        },
        "ratio_grid_argmins": {
            "i": {j: {"ratio_12sig": sig(v[0], 12), "m": v[1], "f": v[2], "s": v[3]} for j, v in rg_i.items()},
            "ii": {j: {"ratio_12sig": sig(v[0], 12), "one_minus_ratio": sig(1 - v[0], 6), "m": fmt_int(v[1]),
                       "L": v[2], "e": v[3], "f": v[4]} for j, v in rg_ii.items()},
            "at_crossover_i": {"ratio_12sig": sig(at_i, 12), "one_minus_ratio": sig(1 - at_i, 6),
                               "m": mci, "f": fci, "s": sci},
            "at_crossover_ii": {"ratio_12sig": sig(at_ii, 12), "one_minus_ratio": sig(1 - at_ii, 6),
                                "m": str(mcc), "L": Lcc, "e": ecc, "f": fcc},
        },
    }
    json.dump(ext, open(os.path.join(HERE, 'extras.json'), 'w'), indent=1)
    print('done', time.time() - t0, file=log, flush=True)


if __name__ == '__main__':
    main()
