#!/usr/bin/env python3
"""QC29 round 2 (PREREG_v2), worker A. Standard library only. Run: python3 -I calc_v2.py
Reuses calc.py (round 1, unchanged) and replaces the calls-per-row formulas:
  V2-1 mode (i): a pencil stage costs 2 calls per row (2 D with D = 1).
  V2-2 both modes: stage count b when s_rep = 0 (repair.tex 199), else (l+2) b = 4b;
       conversions (4 s_rep, 2d calls each) only when s_rep > 0.
Writes results_v2.json and aux_v2.json. Round 1 files are not touched."""
import json, math, sys, time
from fractions import Fraction
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
import calc as C

OUT = C.OUT
S0_MAX = 69          # largest odd m with s_rep = 0 (exact tail, u <= 0); asserted below
S0 = None            # odd m with u <= 0: 3..69 except 63 (filled in main)

def nstages(b, t):
    return b if t == 0 else 4 * b

def calls_i_v2(m, b, t):
    A = 2 * m
    if t == 0:
        return Fraction(2 * b), A                       # b stages x 2 calls, no conversions
    return Fraction(2 * 4 * b) + 4 * t * A, A           # 4b stages x 2 calls + 4 (s/W) 2d

def calls_ii_v2(m, L, e, b, t):
    st, D = C.stage_ii(m, L, e)
    A = 2 * (m + D - 1)
    if t == 0:
        return b * st, A, D
    return 4 * b * st + 4 * t * A, A, D

C.calls_i = calls_i_v2
C.calls_ii = calls_ii_v2

def tex_tau(m):
    """Theorem value s = floor(W/(2m^3)) with W = 2^m (repair.tex 173-175), as a fraction of W."""
    if m > C.TAIL_EXACT_MAX:
        return Fraction(1, 2 * m**3)
    return Fraction((2**m) // (2 * m**3), 2**m)

# ---------------------------------------------------------------- per set
def per_set_v2():
    out, flips = [], {"paper_bound_all_m": [], "tex_floor": []}
    for idx, (m, L, q) in enumerate(C.SETS, start=1):
        e = q.bit_length() - 1
        r, mu, B, u, v, D, b = C.window(m)
        t, rule = C.tau(m, u, v)
        ci, Ai = calls_i_v2(m, b, t)
        cii, Aii, Dr = calls_ii_v2(m, L, e, b, t)
        win_i, win_ii = ci < Ai, cii < Aii
        for name, tt in (("paper_bound_all_m", Fraction(1, 2 * m**3)), ("tex_floor", tex_tau(m))):
            if (calls_i_v2(m, b, tt)[0] < Ai) != win_i or (calls_ii_v2(m, L, e, b, tt)[0] < Aii) != win_ii:
                flips[name].append(idx)
        if D <= 2000:
            hq, hy, nz = C.h_exact(m, u, D)
            h, hflag = hq, True
            l2l2 = C.log2_int(m + h * (b.bit_length() - 1))      # log2(log2(2^m b^h))
            hstr = C.fmt_int(h)
        else:
            l2h, hint = C.log2_h_bound(m, D)
            hflag = False
            if hint is not None:
                l2l2 = C.log2_int(m + hint * (b.bit_length() - 1))
                hstr = C.fmt_int(hint)
            else:
                l2l2 = l2h + C.log2_int(b.bit_length() - 1)
                hstr = "log2:" + C.sig(l2h, 9)
        rec = {"id": idx, "m": C.fmt_int(m), "L": L, "q": C.fmt_int(q), "r": r, "mu": C.fmt_frac(mu),
               "B": str(B), "u": str(u), "v": str(v), "D_pred": str(D), "b": str(b),
               "stages": str(nstages(b, t)), "D_rank": C.fmt_int(Dr), "A_i": C.fmt_int(Ai),
               "A_ii": C.fmt_int(Aii), "log2_W_floor": C.fmt_int(m), "s_rep_frac": C.sig(t, 9),
               "s_rep_rule": rule, "h": hstr, "h_exact": hflag, "log2log2_W_paper": C.sig(l2l2, 9),
               "calls_i": C.sig(ci, 12), "calls_ii": C.sig(cii, 12), "win_i": win_i, "win_ii": win_ii,
               "k_i": C.fmt_int(Ai + m) if win_i else None, "k_ii": C.fmt_int(Aii + m) if win_ii else None}
        extra = {"id": idx, "calls_i_exact": C.fmt_frac(ci), "calls_ii_exact": C.fmt_frac(cii),
                 "kmin_i_any_s": C.fmt_int(Ai + C.s_min_of(ci, Ai, m)) if win_i else None,
                 "kmin_ii_any_s": C.fmt_int(Aii + C.s_min_of(cii, Aii, m)) if win_ii else None}
        out.append((rec, extra))
    return out, flips

# ---------------------------------------------------------------- global, mode (i)
def global_i_v2(MMAX=10**6, taufun=None):
    """calls >= 2b if s_rep = 0, else >= 8b. Win needs that lower bound < 2m."""
    best, n, m0 = None, 0, None
    for m in range(3, MMAX + 1, 2):
        r, mu, B, u, v, D, b = C.window(m)
        lb = 2 * b if u <= 0 else 8 * b
        if lb >= 2 * m:
            continue
        if best is not None and 3 * m - (2 * m).bit_length() > best[0]:
            break
        n += 1
        if m0 is None:
            m0 = m
        t = C.tau(m, u, v)[0] if taufun is None else taufun(m, u, v)
        ci, A = calls_i_v2(m, b, t)
        s = C.s_min_of(ci, A, m)
        if s is None:
            continue
        if best is None or A + s < best[0]:
            best = (A + s, m, ci, A, s)
    return best, m0, n

# ---------------------------------------------------------------- s_rep = 0 region (m <= 69), all pairs
def region0_templates(kcap_exp=210):
    """Every odd m <= 69 and every (L, e) in range with 4 D X <= 2^kcap_exp (larger ones have
    calls > 2^210, far above every k considered). Returns (h, calls, A, m, L, e) sorted by h."""
    res = []
    for m in S0:
        r, mu, B, u, v, Dp, b = C.window(m)
        t = C.tau(m, u, v)[0]
        assert t == 0 and u <= 0
        for L in range(2, 65):
            for e in range(1, 257):
                D = C.d_rank_formula(L, 2**e)
                if 4 * D * (1 + e)**L > 2**kcap_exp:
                    break        # increasing in e
                c, A, Dr = calls_ii_v2(m, L, e, b, t)
                res.append((c - A, c, A, m, L, e))
    res.sort(key=lambda z: z[0])
    return res

def region0_wins(tmpl):
    return [z for z in tmpl if z[0] < 0]

def region0_ratio(k, tmpl):
    """Least cost - k over s_rep = 0 templates at k (none wins, so f = 1 is optimal)."""
    best = None
    for (h, c, A, m, L, e) in tmpl:
        if best is not None and h >= best[0]:
            break
        if A > k:
            continue
        s = k - A
        pen = c * 2**max(0, m - s) - A
        if best is None or pen < best[0]:
            best = (pen, m, L, e, 1, s)
    return best

# ---------------------------------------------------------------- main
def main():
    T0 = time.time()
    log = open(OUT + "run_v2.log", "w")
    def say(*a):
        print(*a, round(time.time() - T0), file=log, flush=True)
    # s_rep = 0 exactly for odd m <= 69
    global S0
    zero = [m for m in range(3, 10**4, 2) if C.window(m)[3] <= 0]
    assert max(zero) == S0_MAX and zero == [m for m in range(3, S0_MAX + 1, 2) if m != 63]
    S0 = zero
    for m in range(3, 10**4, 2):
        r, mu, B, u, v, D, b = C.window(m)
        assert (C.tau(m, u, v)[0] == 0) == (m in zero)
        if m in zero:
            assert D >= m and b >= m        # window covers 0..m, so b >= D >= m

    sets, flips = per_set_v2()
    say("sets done", flips)

    gi, gi_m0, gi_n = global_i_v2()
    gi_pb = global_i_v2(taufun=lambda m, u, v: Fraction(1, 2 * m**3))[0]
    say("global i", gi[:2], gi_m0, gi_n, "paper-bound-all-m", gi_pb[:2])

    tmpl0 = region0_templates()
    w0 = region0_wins(tmpl0)
    assert not w0, w0[:3]
    say("region0 templates", len(tmpl0), "min h", tmpl0[0][:1], tmpl0[0][3:])

    gii, ties, first, nsmall, checked = C.global_ii()
    assert nsmall == 0 and min(first.values()) > 10**5
    say("global ii", gii, ties, len(first), checked)

    # V2-4: batch counts the q^L labels, W = 2^m q^L, at the mode (ii) argmin template
    mA, LA, eA = gii[1], gii[2], gii[3]
    k_chk, cA, AA, DrA, bA = C.check_ii(mA, LA, eA)
    assert k_chk == gii[0]
    sl = C.s_min_of(cA, AA, mA + LA * eA)
    k_lab = AA + sl
    say("labels k", k_lab, k_lab - gii[0])

    # ratio grid, mode (i): full brute force (calc.ratio_i_at with v2 calls)
    rg_i, rg_i_info = {}, {}
    for j in range(3, 13):
        rat, info = C.ratio_i_at(2**j)
        rg_i[str(j)] = C.sig(rat, 6)
        rg_i_info[str(j)] = [C.sig(x, 12) if isinstance(x, Fraction) else str(x) for x in info]
    rat_ci, info_ci = C.ratio_i_at(gi[0])
    say("ratio i", rg_i, C.sig(rat_ci, 6), info_ci)

    # ratio grid, mode (ii)
    IV = C.intervals(400)
    h_m3 = C.h_of(3, 2, 1)                          # v2 value, achievable at every k >= 11
    keep = C.prep_ratio_ii(IV, h_m3)               # m > 69 part (4b formula valid there)
    keep = [(L, e, D, pts + [(63, C.h_of(63, L, e)), (71, C.h_of(71, L, e))], lm) for (L, e, D, pts, lm) in keep]
    say("ratio ii pairs kept", len(keep), "h_m3", h_m3)
    kst = gii[0]
    rg_ii, rg_ii_info = {}, {}
    for j in range(3, 201):
        k = 2**j
        if j <= 7:
            rat, info = C.ratio_ii_small(k)
        elif k < kst:
            try:
                r1, i1 = C.ratio_ii_below(k, keep)
            except TypeError:            # no kept m > 69 pair fits at this k
                r1, i1 = None, None
            b0 = region0_ratio(k, tmpl0)
            assert b0 is not None or i1 is not None
            if i1 is None or (b0 is not None and b0[0] < i1[0]):
                rat, info = 1 + Fraction(b0[0], k), b0
            else:
                rat, info = r1, i1
        else:
            rat, info, nev = C.ratio_ii_win(k, first, IV)
            info = list(info[1]) + ["n_eval=%d" % nev]
        rg_ii[str(j)] = C.sig(rat, 6)
        rg_ii_info[str(j)] = [C.sig(x, 12) if isinstance(x, Fraction) else str(x) for x in info]
        if j % 10 == 0:
            say("ratio ii j", j, rg_ii[str(j)])
    bestc = None
    for (mm, L, e) in ties:
        k, c, A, Dr, b = C.check_ii(mm, L, e)
        s = kst - A
        cost = c * 2**max(0, mm - s) + s
        bestc = cost if bestc is None or cost < bestc else bestc
    rat_cii = Fraction(bestc) / kst
    rat_b, info_b, nev = C.ratio_ii_win(kst, first, IV)
    assert rat_b == rat_cii

    results = {
        "sets": [s for s, x in sets],
        "global": {"i": {"k": C.fmt_int(gi[0]), "m": C.fmt_int(gi[1]), "L": None, "q": None},
                   "ii": {"k": C.fmt_int(gii[0]), "m": C.fmt_int(gii[1]), "L": gii[2], "q": C.fmt_int(2**gii[3])},
                   "ii_labels": {"log2_k": C.sig(C.log2_int(k_lab), 9)}},
        "ratio_grid": {"i": rg_i, "ii": rg_ii, "at_crossover": {"i": C.sig(rat_ci, 6), "ii": C.sig(rat_cii, 6)}},
    }
    with open(OUT + "results_v2.json", "w") as fh:
        json.dump(results, fh, indent=1)
    aux = {"per_set_extra": [x for s, x in sets], "tau_rule_flips_win_in_sets": flips,
           "global_i": {"k": gi[0], "m": gi[1], "calls": C.sig(gi[2], 15), "A": gi[3], "s": gi[4],
                        "least_m_passing_filter": gi_m0, "n_candidates": gi_n,
                        "paper_bound_all_m": [gi_pb[0], gi_pb[1]]},
           "global_ii": {"k": C.fmt_int(gii[0]), "m": C.fmt_int(gii[1]), "L": gii[2], "e": gii[3],
                         "ties": [[C.fmt_int(a), b, c] for a, b, c in ties], "n_pairs_winning": len(first),
                         "n_window_checks": checked, "region_s0_templates": len(tmpl0),
                         "region_s0_min_calls_minus_A": str(tmpl0[0][0]), "region_s0_argmin": list(tmpl0[0][3:])},
           "ii_labels": {"k": C.fmt_int(k_lab), "k_minus_k_floor": str(k_lab - gii[0]), "s": C.fmt_int(sl),
                         "log2_W": C.fmt_int(mA + LA * eA)},
           "ratio_i_argmins": rg_i_info,
           "ratio_i_crossover_argmin": [str(x) if not isinstance(x, Fraction) else C.sig(x, 12) for x in info_ci],
           "ratio_ii_argmins": rg_ii_info,
           "runtime_s": round(time.time() - T0)}
    with open(OUT + "aux_v2.json", "w") as fh:
        json.dump(aux, fh, indent=1)
    say("done")

if __name__ == "__main__":
    main()
