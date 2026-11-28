#!/usr/bin/env python3
"""QC29 v3, route R1, track (a), calculator A.

Exact counts for the batched radix-2 construction (spec v3_spec_R1.md).
Standard library only; all exact outputs use int and Fraction.
Run: python3 -I calc.py   (writes results.json next to this file)
"""
import json
import math
import os
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
M_MAX = 3000
RHOS = (2, 3, 4)
PREDS = ("P1", "P2")
WINDOWS = ("Wp", "Wf")
BATCHES = ("Bi", "Be")


def binom_row(m):
    row = [1] * (m + 1)
    for c in range(1, m + 1):
        row[c] = row[c - 1] * (m - c + 1) // c
    return row


def prefix(row):
    p = [0]
    for x in row:
        p.append(p[-1] + x)
    return p  # mass of [u, v] = p[v+1] - p[u]


def stages(pred, D):
    """Predictor stage count S for degree bound D."""
    if pred == "P2":
        return D
    b = 1
    while b < max(2, D):
        b *= 2
    return b


def hoeffding_window(m):
    """Paper repair.tex lines 64-69 at ell = 2 (mu = m/2, B = ceil(sqrt(2 m r)))."""
    r = 0
    while 2 ** r < 2 * m:
        r += 1
    B = math.isqrt(2 * m * r)
    if B * B < 2 * m * r:
        B += 1
    # u = floor(m/2 - B), v = ceil(m/2 + B), exact integer arithmetic
    u = (m - 2 * B) // 2
    v = -((-(m + 2 * B)) // 2)
    return u, v


def window_mass(pre, m, u, v):
    lo, hi = max(u, 0), min(v, m)
    if lo > hi:
        return 0
    return pre[hi + 1] - pre[lo]


def calls_num(rho, S, mass, m):
    """calls * 2^m as an integer.  calls = 2 rho S + 4 t A, A = 2m, t = (2^m - mass)/2^m.
    If no row is outside the window (t = 0) there is one application and no table: 2 S."""
    W = 1 << m
    if mass == W:
        return 2 * S * W
    return 2 * rho * S * W + 8 * m * (W - mass)


def centred_u(m, D):
    # smallest u maximising the binomial mass of [u, u + D]; see NOTES.md for the proof
    return (m - D) // 2


def best_window_wf(rho, pred, m, pre):
    """Exhaustive minimum of calls over 0 <= u <= v <= m (reduced to centred windows).
    Returns (calls_num, u, v, D, S, mass).  Tie: smallest calls, then smallest u, then smallest v."""
    W = 1 << m
    best = None
    for D in range(0, m + 1):
        S = stages(pred, D)
        if best is not None and D < m and 2 * rho * S * W >= best[0]:
            # t > 0 for D < m, so calls > 2 rho S * 2^m / 2^m >= best: no smaller D' < m can help
            # (S is nondecreasing in D); still evaluate D = m separately (one application).
            Dm = m
            Sm = stages(pred, Dm)
            cand = (calls_num(rho, Sm, W, m), 0, m, Dm, Sm, W)
            if cand[0] < best[0] or (cand[0] == best[0] and (cand[1], cand[2]) < (best[1], best[2])):
                best = cand
            break
        u = centred_u(m, D)
        v = u + D
        mass = window_mass(pre, m, u, v)
        cn = calls_num(rho, S, mass, m)
        cand = (cn, u, v, D, S, mass)
        if best is None or cn < best[0] or (cn == best[0] and (u, v) < (best[1], best[2])):
            best = cand
    return best


def brute_window(rho, pred, m, pre):
    best = None
    for u in range(0, m + 1):
        for v in range(u, m + 1):
            D = v - u
            S = stages(pred, D)
            mass = window_mass(pre, m, u, v)
            cn = calls_num(rho, S, mass, m)
            cand = (cn, u, v, D, S, mass)
            if best is None or cn < best[0] or (cn == best[0] and (u, v) < (best[1], best[2])):
                best = cand
    return best


def cost_per_entry(target, batch, calls, m):
    """(construction cost, baseline cost) per entry, both Fractions."""
    A = 2 * m
    if batch == "Bi":
        s = m
        k = 3 * m
    else:
        s = 0
        k = 2 * m
    if target == "butterfly":
        return calls + s, Fraction(k)
    # Sussman: (3/4) k + 1/4 per entry; inactive bits by Sussman's circuit for Bi
    if batch == "Bi":
        return calls + Fraction(3, 4) * s + Fraction(1, 4), Fraction(3, 4) * k + Fraction(1, 4)
    return calls, Fraction(3, 4) * k + Fraction(1, 4)


def sig12(fr, n=12):
    """Exact rounding (half up) of a positive Fraction to n significant digits, plain decimal."""
    fr = Fraction(fr)
    if fr == 0:
        return "0"
    neg = fr < 0
    fr = abs(fr)
    e = math.floor(math.log10(fr.numerator) - math.log10(fr.denominator))
    while Fraction(10) ** e > fr:
        e -= 1
    while Fraction(10) ** (e + 1) <= fr:
        e += 1
    scaled = fr * Fraction(10) ** (n - 1 - e)
    q = math.floor(scaled + Fraction(1, 2))
    if q == 10 ** n:
        q //= 10
        e += 1
    digits = str(q)
    # value = q * 10^(e - n + 1)
    point = e + 1  # digits before the decimal point
    if point <= 0:
        s = "0." + "0" * (-point) + digits
    elif point >= n:
        s = digits + "0" * (point - n)
    else:
        s = digits[:point] + "." + digits[point:]
    return ("-" if neg else "") + s


def frac_str(fr):
    fr = Fraction(fr)
    return "%d/%d" % (fr.numerator, fr.denominator)


def main():
    # precompute binomial prefix sums lazily per m
    pre_cache = {}

    def pre(m):
        if m not in pre_cache:
            pre_cache[m] = prefix(binom_row(m))
        return pre_cache[m]

    # self-check: centred-window reduction equals brute force over all windows
    for rho in RHOS:
        for pred in PREDS:
            for m in range(1, 41):
                a = best_window_wf(rho, pred, m, pre(m))
                b = brute_window(rho, pred, m, pre(m))
                assert a == b, (rho, pred, m, a, b)

    # window choice per (rho, pred, window, m): (calls Fraction, u, v, D, S, t Fraction)
    def choose(rho, pred, window, m):
        p = pre(m)
        W = 1 << m
        if window == "Wf":
            cn, u, v, D, S, mass = best_window_wf(rho, pred, m, p)
        else:
            u, v = hoeffding_window(m)
            D = v - u  # paper's D, not clamped
            S = stages(pred, D)
            mass = window_mass(p, m, u, v)
            cn = calls_num(rho, S, mass, m)
        return Fraction(cn, W), u, v, D, S, Fraction(W - mass, W)

    variants = []
    # cache choices since the batch and target do not change the argmin
    choice_cache = {}
    for rho in RHOS:
        for pred in PREDS:
            for window in WINDOWS:
                for batch in BATCHES:
                    rec = {"rho": rho, "pred": pred, "window": window, "batch": batch}
                    for target in ("butterfly", "sussman"):
                        found = None
                        for m in range(2, M_MAX + 1):
                            key = (rho, pred, window, m)
                            if key not in choice_cache:
                                choice_cache[key] = choose(rho, pred, window, m)
                            calls, u, v, D, S, t = choice_cache[key]
                            ours, base = cost_per_entry(target, batch, calls, m)
                            if ours < base:
                                k = 3 * m if batch == "Bi" else 2 * m
                                found = {"k": k, "m": m, "u": u, "v": v, "D": D, "S": S,
                                         "t": frac_str(t), "calls": frac_str(calls),
                                         "ratio": sig12(ours / base)}
                                break
                        rec[target] = found
                    variants.append(rec)
                    print(rho, pred, window, batch,
                          None if rec["butterfly"] is None else (rec["butterfly"]["k"], rec["butterfly"]["m"]),
                          None if rec["sussman"] is None else (rec["sussman"]["k"], rec["sussman"]["m"]),
                          flush=True)

    # control
    ctrl = [r for r in variants if r["rho"] == 4 and r["pred"] == "P1" and r["window"] == "Wp" and r["batch"] == "Bi"][0]
    assert ctrl["butterfly"]["k"] == 6147 and ctrl["butterfly"]["m"] == 2049, ctrl

    # budget: Be, P2, Wf, rho = 2, 3, k = 16, 20, ..., 40 (m = k/2)
    budget = {"butterfly": {}, "sussman": {}}
    for target in ("butterfly", "sussman"):
        for rho in (2, 3):
            out = {}
            for k in range(16, 41, 4):
                m = k // 2
                p = pre(m)
                W = 1 << m
                A = 2 * m
                base = Fraction(A) if target == "butterfly" else Fraction(3, 4) * k + Fraction(1, 4)
                best = None
                for D in range(0, m + 1):
                    S = D  # P2
                    u = centred_u(m, D)
                    v = u + D
                    mass = window_mass(p, m, u, v)
                    t = Fraction(W - mass, W)
                    if mass == W:
                        apps = 1
                        num = base
                    else:
                        apps = rho
                        num = base - 4 * t * A
                    if S == 0:
                        assert num <= 0  # no stage, and the table alone never wins
                        continue
                    beta = num / (apps * S)
                    if best is None or beta > best[0] or (beta == best[0] and u < best[1]):
                        best = (beta, u, v)
                # brute-force confirmation over all windows
                bb = None
                for u in range(0, m + 1):
                    for v in range(u + 1, m + 1):
                        mass = window_mass(p, m, u, v)
                        t = Fraction(W - mass, W)
                        if mass == W:
                            beta = base / (v - u)
                        else:
                            beta = (base - 4 * t * A) / (rho * (v - u))
                        if bb is None or beta > bb[0] or (beta == bb[0] and u < bb[1]):
                            bb = (beta, u, v)
                assert bb == best, (target, rho, k, bb, best)
                out[str(k)] = {"beta": frac_str(best[0]), "u": best[1], "v": best[2]}
                print("budget", target, rho, k, best[0], float(best[0]), best[1], best[2], flush=True)
            budget[target]["rho=%d" % rho] = out

    with open(os.path.join(HERE, "results.json"), "w") as fh:
        json.dump({"variants": variants, "budget": budget}, fh, indent=1)
    print("wrote results.json")


if __name__ == "__main__":
    main()
