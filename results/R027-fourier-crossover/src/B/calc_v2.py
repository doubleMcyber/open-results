"""QC29 calculator B, round 2 (PREREG_v2). Run: python3 -I calc_v2.py  (writes results_v2.json, extras_v2.json).
Round 1 files are unchanged; this driver imports them and the v2 changes in core_v2.py, search_v2.py, ratio_v2.py."""
import sys, os, json, time
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from fractions import Fraction
from core import (trim, window, drank, drank_brute, srep_frac, h_exact, log2_int, log2_hbound,
                  fmt_int, fmt_frac, sig)
from core_v2 import calls_i_v2, calls_ii_v2, n_stages, log2log2_paper_v2
from search import mode_ii
from search_v2 import mode_i_v2, check_i_exact, zero_region_ii_wins, zero_tail_ms
import ratio_v2
from calc import SETS


def exact_str(x):
    x = Fraction(x)
    if x.denominator.bit_length() > 400 or abs(x.numerator).bit_length() > 400:
        return f"{sig(x, 30)} (exact rational too long)"
    return fmt_frac(x)


def one_set(idx, m, L, e):
    q = 1 << e
    w = window(m)
    tail, rule = srep_frac(m, w)
    ci, Ai = calls_i_v2(m, w, tail)
    cii, Aii, D = calls_ii_v2(m, L, e, w, tail)
    if w['D'] <= 2000:
        hq, hI, _, _ = h_exact(m, w)
        hval, hlog2, hflag = hq, None, True
    else:
        hlog2, S = log2_hbound(m, w['D'])
        hval, hflag = S, False
    l2l2 = log2log2_paper_v2(m, w, hval, hlog2)
    win_i, win_ii = ci < Ai, cii < Aii
    tb, _ = srep_frac(m, w, 'paper_bound')
    alt = (calls_i_v2(m, w, tb)[0] < Ai, calls_ii_v2(m, L, e, w, tb)[0] < Aii)
    rec = {
        "id": idx, "m": fmt_int(m), "L": L, "q": fmt_int(q), "r": w['r'], "mu": fmt_frac(w['mu']),
        "B": fmt_int(w['B']), "u": fmt_int(w['u']), "v": fmt_int(w['v']), "D_pred": fmt_int(w['D']),
        "b": fmt_int(w['b']), "stages": fmt_int(n_stages(w, tail)), "D_rank": fmt_int(D),
        "A_i": fmt_int(Ai), "A_ii": fmt_int(Aii), "log2_W_floor": fmt_int(m),
        "s_rep_frac": sig(tail, 9), "s_rep_rule": rule,
        "h": fmt_int(hval) if hval is not None else 'log2:' + trim(format(hlog2, '.9g')),
        "h_exact": hflag, "log2log2_W_paper": trim(format(l2l2, '.9g')),
        "calls_i": sig(ci, 12), "calls_ii": sig(cii, 12),
        "win_i": win_i, "win_ii": win_ii,
        "k_i": fmt_int(Ai + m) if win_i else None,
        "k_ii": fmt_int(Aii + m) if win_ii else None,
    }
    extra = {"id": idx, "calls_i_exact": exact_str(ci), "calls_ii_exact": exact_str(cii),
             "s_rep_frac_exact": exact_str(tail), "s_rep_is_zero": tail == 0,
             "win_with_paper_bound": alt,
             "k_ii_alt_W_with_labels": fmt_int(Aii + m + L * e) if win_ii else None,
             "margin_i_A_minus_calls": sig(Ai - ci, 12), "margin_ii_A_minus_calls": sig(Aii - cii, 12)}
    return rec, extra


def main():
    t0 = time.time()
    log = open(os.path.join(HERE, 'run_log_v2.txt'), 'w')
    for L, q in [(2, 2), (3, 2), (6, 2), (2, 4), (3, 4), (4, 4), (2, 8), (3, 8), (2, 16), (2, 32)]:
        assert drank_brute(L, q) == drank(L, q), (L, q)
    sets, extras = [], []
    for idx, (m, L, e) in enumerate(SETS, start=1):
        rec, ex = one_set(idx, m, L, e)
        sets.append(rec); extras.append(ex)
    print('sets', time.time() - t0, file=log, flush=True)
    # global mode (i)
    (ki, mi, ji), first_i = mode_i_v2(10**6)
    assert check_i_exact(mi, ji) and not check_i_exact(mi - 2, 0) and not check_i_exact(mi, ji + 1)
    # global mode (ii): s_rep > 0 region is the round 1 search (same formulas there); s_rep = 0 region checked exactly
    zw = zero_region_ii_wins()
    assert zw == [], zw
    (kii, mii, Lii, eii, jii), alt, per = mode_ii('bound')
    wv = window(mii)
    c, A, _ = calls_ii_v2(mii, Lii, eii, wv, srep_frac(mii, wv)[0])
    assert c < A and kii == A + mii - jii
    wv2 = window(mii - 2)
    c2, A2, _ = calls_ii_v2(mii - 2, Lii, eii, wv2, srep_frac(mii - 2, wv2)[0])
    print('global', time.time() - t0, file=log, flush=True)
    # ratio grid
    rg_i = {}
    for j in range(3, 13):
        N, m, f, s = ratio_v2.grid_i(2 ** j)
        rg_i[str(j)] = (Fraction(N, 2 ** j), m, f, s)
    Nci, mci, fci, sci = ratio_v2.grid_i(ki)
    at_i = Fraction(Nci, ki)
    print('grid i', time.time() - t0, file=log, flush=True)
    g = ratio_v2.grid_ii([2 ** j for j in range(3, 201)] + [kii])
    rg_ii = {}
    for j in range(3, 201):
        _, (m, L, e, f) = g[2 ** j]
        rg_ii[str(j)] = (Fraction(ratio_v2.exact_N('ii', 2 ** j, m, f, L, e), 2 ** j), m, L, e, f)
    _, (mcc, Lcc, ecc, fcc) = g[kii]
    at_ii = Fraction(ratio_v2.exact_N('ii', kii, mcc, fcc, Lcc, ecc), kii)
    print('grid ii', time.time() - t0, file=log, flush=True)
    results = {
        "sets": sets,
        "global": {"i": {"k": fmt_int(ki), "m": fmt_int(mi), "L": None, "q": None},
                   "ii": {"k": fmt_int(kii), "m": fmt_int(mii), "L": Lii, "q": fmt_int(1 << eii)},
                   "ii_labels": {"log2_k": trim(format(log2_int(alt[0]), '.9g'))}},
        "ratio_grid": {"i": {j: sig(v[0], 6) for j, v in rg_i.items()},
                       "ii": {j: sig(v[0], 6) for j, v in rg_ii.items()},
                       "at_crossover": {"i": sig(at_i, 6), "ii": sig(at_ii, 6)}},
    }
    json.dump(results, open(os.path.join(HERE, 'results_v2.json'), 'w'), indent=1)
    ext = {
        "sets": extras,
        "zero_tail_m": zero_tail_ms(),
        "global_detail": {
            "i": {"k": ki, "m": mi, "pad_bits_j": ji, "f": 1, "first_winning_m": first_i},
            "ii": {"k": str(kii), "m": str(mii), "L": Lii, "e": eii, "pad_bits_j": jii, "f": 1,
                   "margin_A_minus_calls": sig(A - c, 12), "margin_at_m_minus_2": sig(A2 - c2, 12)},
            "ii_labels_W_2^m_q^L": {"k": str(alt[0]), "m": str(alt[1]), "L": alt[2], "e": alt[3]},
        },
        "ratio_grid_argmins": {
            "i": {j: {"ratio_12sig": sig(v[0], 12), "m": v[1], "f": v[2], "s": v[3]} for j, v in rg_i.items()},
            "ii": {j: {"ratio_12sig": sig(v[0], 12), "one_minus_ratio": sig(1 - v[0], 6), "m": fmt_int(v[1]),
                       "L": v[2], "e": v[3], "f": v[4]} for j, v in rg_ii.items()},
            "at_crossover_i": {"ratio_12sig": sig(at_i, 12), "m": mci, "f": fci, "s": sci},
            "at_crossover_ii": {"ratio_12sig": sig(at_ii, 12), "one_minus_ratio": sig(1 - at_ii, 6),
                                "m": str(mcc), "L": Lcc, "e": ecc, "f": fcc},
        },
    }
    json.dump(ext, open(os.path.join(HERE, 'extras_v2.json'), 'w'), indent=1)
    print('done', time.time() - t0, file=log, flush=True)


if __name__ == '__main__':
    main()
