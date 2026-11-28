"""QC29 v3 route R1, track (a), calculator B. Exact integer and rational arithmetic.

Run: python3 -I calc.py   (writes results.json next to this file)
"""
import json
import math
import os
from fractions import Fraction

MMAX = 3000
RHOS = (2, 3, 4)
PREDS = ("P1", "P2")
WINDOWS = ("Wp", "Wf")
BATCHES = ("Bi", "Be")
TARGETS = ("butterfly", "sussman")


def prefix_binomials(m):
    """pre[i] = sum_{c < i} binom(m, c), i = 0..m+1."""
    pre = [0]
    c = 1
    for i in range(m + 1):
        pre.append(pre[-1] + c)
        c = c * (m - i) // (i + 1)
    return pre


def outside(pre, m, u, v):
    """Number of shifts (out of 2^m) whose count lies outside [u, v]."""
    lo = max(u, 0)
    hi = min(v, m)
    return pre[m + 1] - (pre[hi + 1] - pre[lo])


def stages(pred, D):
    if pred == "P2":
        return D
    b = 2
    while b < max(2, D):
        b *= 2
    return b


def paper_window(m):
    """repair.tex 64-68 at l = 2."""
    r = 0
    while 2 ** r < 2 * m:
        r += 1
    B = math.isqrt(2 * m * r - 1) + 1          # ceil(sqrt(2 m r))
    u = (2 * (m // 2) - 2 * B) // 2            # floor(m/2 - B)
    v = (m + 1) // 2 + B                       # ceil(m/2 + B)
    return u, v


def scaled_calls(pre, m, rho, pred, u, v):
    """calls * 2^m as an integer, with S and the outside count."""
    S = stages(pred, v - u)
    T = outside(pre, m, u, v)
    if u <= 0 and v >= m:                      # exact everywhere
        assert T == 0
        return (2 * S) << m, S, T
    A = 2 * m
    return ((2 * rho * S) << m) + 4 * A * T, S, T


def best_window(pre, m, rho, pred, window):
    """Minimum calls; ties by smallest u, then smallest D."""
    if window == "Wp":
        u, v = paper_window(m)
        N, S, T = scaled_calls(pre, m, rho, pred, u, v)
        return N, u, v, S, T
    best = None
    for D in range(m + 1):
        u = (m - D) // 2                       # centred, lower one on ties
        N, S, T = scaled_calls(pre, m, rho, pred, u, u + D)
        key = (N, u, D)
        if best is None or key < best[0]:
            best = (key, (N, u, u + D, S, T))
    return best[1]


def costs(target, batch, m, calls):
    """(construction cost per entry, baseline cost per entry, k)."""
    A = 2 * m
    s = m if batch == "Bi" else 0
    k = A + s
    if target == "butterfly":
        return calls + s, Fraction(A + s), k
    if batch == "Bi":
        mine = calls + Fraction(3, 4) * s + Fraction(1, 4)
    else:
        mine = calls
    return mine, Fraction(3, 4) * k + Fraction(1, 4), k


def frac(x):
    x = Fraction(x)
    return "%d/%d" % (x.numerator, x.denominator)


def sig12(x):
    """12 significant digits of a positive rational, round half even, integers only."""
    x = Fraction(x)
    assert x > 0
    n, d = x.numerator, x.denominator
    e = len(str(n)) - len(str(d))
    if Fraction(10) ** e > x:
        e -= 1
    assert Fraction(10) ** e <= x < Fraction(10) ** (e + 1)
    q = round(x / Fraction(10) ** (e - 11))
    if q == 10 ** 12:
        q //= 10
        e += 1
    digits = str(q)
    if 0 <= e < 11:
        return digits[: e + 1] + "." + digits[e + 1:]
    if -5 < e < 0:
        return "0." + "0" * (-e - 1) + digits
    return digits[0] + "." + digits[1:] + "e%d" % e


def variants():
    found = {}
    keys = [(r, p, w, b) for r in RHOS for p in PREDS for w in WINDOWS for b in BATCHES]
    pending = {(key, t) for key in keys for t in TARGETS}
    for m in range(1, MMAX + 1):
        if not pending:
            break
        pre = prefix_binomials(m)
        cache = {}
        for item in sorted(pending):
            (rho, pred, window, batch), target = item
            ck = (rho, pred, window)
            if ck not in cache:
                cache[ck] = best_window(pre, m, rho, pred, window)
            N, u, v, S, T = cache[ck]
            calls = Fraction(N, 1 << m)
            mine, base, k = costs(target, batch, m, calls)
            if mine < base:
                found[item] = {
                    "k": k, "m": m, "u": u, "v": v, "D": v - u, "S": S,
                    "t": frac(Fraction(T, 1 << m)), "calls": frac(calls),
                    "ratio": sig12(mine / base),
                }
                pending.discard(item)
    out = []
    for key in keys:
        rho, pred, window, batch = key
        out.append({"rho": rho, "pred": pred, "window": window, "batch": batch,
                    "butterfly": found.get((key, "butterfly")),
                    "sussman": found.get((key, "sussman"))})
    return out


def budget():
    """Be, P2, Wf: supremum stage cost beta (calls per stage) over all windows."""
    out = {t: {} for t in TARGETS}
    for target in TARGETS:
        for rho in (2, 3):
            row = {}
            for k in range(16, 41, 4):
                m = k // 2
                A = 2 * m
                pre = prefix_binomials(m)
                base = costs(target, "Be", m, Fraction(0))[1]
                best = None
                # D = 0 has no stage and 4 t A >= 2 A > base, so it never wins.
                assert all(base - 4 * A * Fraction(outside(pre, m, u, u), 1 << m) < 0
                           for u in range(m + 1))
                for u in range(m + 1):                 # brute force over all windows
                    for v in range(u + 1, m + 1):
                        S = v - u
                        t = Fraction(outside(pre, m, u, v), 1 << m)
                        if u == 0 and v == m:
                            beta = base / S
                        else:
                            beta = (base - 4 * t * A) / (rho * S)
                        key = (-beta, u, S)
                        if best is None or key < best[0]:
                            best = (key, {"beta": frac(beta), "u": u, "v": v})
                row[str(k)] = best[1]
            out[target]["rho=%d" % rho] = row
    return out


def main():
    res = {"variants": variants(), "budget": budget()}
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json")
    with open(path, "w") as fh:
        json.dump(res, fh, indent=1)
        fh.write("\n")
    for e in res["variants"]:
        for t in TARGETS:
            r = e[t]
            head = (e["rho"], e["pred"], e["window"], e["batch"], t)
            if r is None:
                print(*head, "null")
            else:
                c = Fraction(r["calls"])
                tt = Fraction(r["t"])
                print(*head, "k", r["k"], "m", r["m"], "u", r["u"], "v", r["v"], "D", r["D"],
                      "S", r["S"], "t~%.4g" % float(tt), "calls~%.6f" % float(c), "ratio", r["ratio"])
    for t in TARGETS:
        for rr, row in res["budget"][t].items():
            for k, r in row.items():
                print("beta", t, rr, k, r["beta"], "~%.5f" % float(Fraction(r["beta"])), r["u"], r["v"])


if __name__ == "__main__":
    main()
