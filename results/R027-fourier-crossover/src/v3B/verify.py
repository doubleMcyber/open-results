"""Independent checks of results.json: math.comb tails, every window (u, v), and a per-frequency
toy of the rho = 2, 3 repairs with predictor P2 over F_65537. Run: python3 -I verify.py"""
import json
import math
import os
import random
from fractions import Fraction as Q

here = os.path.dirname(os.path.abspath(__file__))
res = json.load(open(os.path.join(here, "results.json")))


def S_of(pred, D):
    return D if pred == "P2" else 1 << max(1, (max(2, D) - 1).bit_length())


def calls_of(row, m, rho, pred, u, v):
    S = S_of(pred, v - u)
    if u <= 0 and v >= m:
        return Q(2 * S), Q(0), S
    t = Q(sum(row[c] for c in range(m + 1) if c < u or c > v), 2 ** m)
    return 2 * rho * S + 8 * m * t, t, S


def wins(target, batch, m, calls):
    k = 3 * m if batch == "Bi" else 2 * m
    s = m if batch == "Bi" else 0
    if target == "butterfly":
        return (calls + s) / (2 * m + s) < 1
    cost = calls + (Q(3, 4) * s + Q(1, 4) if batch == "Bi" else 0)
    return cost < Q(3, 4) * k + Q(1, 4)


# 1. Reported rows, recomputed.
for e in res["variants"]:
    for target in ("butterfly", "sussman"):
        r = e[target]
        if r is None:
            continue
        m = r["m"]
        row = [math.comb(m, c) for c in range(m + 1)]
        calls, t, S = calls_of(row, m, e["rho"], e["pred"], r["u"], r["v"])
        assert (calls, t, S) == (Q(r["calls"]), Q(r["t"]), r["S"])
        assert r["k"] == (3 if e["batch"] == "Bi" else 2) * m and r["D"] == r["v"] - r["u"]
        assert wins(target, e["batch"], m, calls)
print("rows recomputed: ok")

# 2. Wf: every window 0 <= u <= v <= m, every m up to the largest reported Wf m.
wf = [e for e in res["variants"] if e["window"] == "Wf"]
top = max(e[t]["m"] for e in wf for t in ("butterfly", "sussman") if e[t])
assert all(e[t] for e in wf for t in ("butterfly", "sussman"))
first = {}
for m in range(1, top + 1):
    pre = [0]
    for c in range(m + 1):
        pre.append(pre[-1] + math.comb(m, c))
    for rho in (2, 3, 4):
        for pred in ("P1", "P2"):
            best = None
            for u in range(m + 1):
                for v in range(u, m + 1):
                    S = S_of(pred, v - u)
                    if u == 0 and v == m:
                        n = (2 * S) << m
                    else:
                        n = ((2 * rho * S) << m) + 8 * m * (pre[m + 1] - pre[v + 1] + pre[u])
                    if best is None or (n, u, v) < best:
                        best = (n, u, v)
            calls = Q(best[0], 2 ** m)
            for batch in ("Bi", "Be"):
                for target in ("butterfly", "sussman"):
                    key = (rho, pred, batch, target)
                    if key not in first and wins(target, batch, m, calls):
                        first[key] = (m, best[1], best[2], calls)
for e in wf:
    for target in ("butterfly", "sussman"):
        r = e[target]
        got = first[(e["rho"], e["pred"], e["batch"], target)]
        assert got == (r["m"], r["u"], r["v"], Q(r["calls"])), (e, target, got)
print("Wf brute force over all windows up to m =", top, ": ok")

# 3. Wp: no earlier m wins (S >= D and 2 rho S is a lower bound on calls for a proper window).
done = 0
for e in res["variants"]:
    if e["window"] != "Wp":
        continue
    for target in ("butterfly", "sussman"):
        r = e[target]
        for m in range(1, r["m"] if r else 3001):
            rr = (2 * m - 1).bit_length()
            B = next(b for b in range(math.isqrt(2 * m * rr), 10 ** 9) if b * b >= 2 * m * rr)
            u, v = math.floor(Q(m, 2) - B), math.ceil(Q(m, 2) + B)
            S = S_of(e["pred"], v - u)
            full = u <= 0 and v >= m
            low = Q(2 * S if full else 2 * e["rho"] * S)
            if wins(target, e["batch"], m, low):
                calls = calls_of([math.comb(m, c) for c in range(m + 1)], m, e["rho"], e["pred"], u, v)[0]
                assert not wins(target, e["batch"], m, calls), (e["rho"], e["pred"], target, m)
        done += 1
print("Wp minimality (and nulls to m = 3000): ok,", done, "cases")

# 4. Toy: spectral-domain check at every frequency, every window, all 2^m shifts.
p = 65537
rng = random.Random(20261127)


def horner(m, u, v, beta, c):
    """Newton-Horner in C_beta acting as the scalar c; D stages."""
    acc = 1
    for h in range(v - u, 0, -1):
        acc = (1 - 2 * pow(h, -1, p) * (c - u - h + 1) * acc) % p
    return (-1) ** ((u - sum(beta)) % 2) * acc % p


def solve(M, y):
    """One solution of M a = y over F_p; M has full row rank."""
    rows = [list(r) + [b] for r, b in zip(M, y)]
    n = len(M[0]) if M else 0
    piv = []
    i = 0
    for j in range(n):
        h = next((h for h in range(i, len(rows)) if rows[h][j]), None)
        if h is None:
            continue
        rows[i], rows[h] = rows[h], rows[i]
        inv = pow(rows[i][j], -1, p)
        rows[i] = [x * inv % p for x in rows[i]]
        for h in range(len(rows)):
            if h != i and rows[h][j]:
                f = rows[h][j]
                rows[h] = [(a - f * b) % p for a, b in zip(rows[h], rows[i])]
        piv.append(j)
        i += 1
    assert all(r[-1] == 0 for r in rows[i:])
    a = [0] * n
    for h, j in enumerate(piv):
        a[j] = rows[h][-1]
    return a


checks = 0
unrepaired_fail = 0
skipped_div_fail = 0
for m in (3, 4, 5):
    W = 2 ** m
    shifts = [[(b >> j) & 1 for j in range(m)] for b in range(W)]
    for u in range(m + 1):
        for v in range(u, m + 1):
            for freq in range(W):
                k = shifts[freq]
                z = (-1) ** sum(k) % p
                cnt = [sum((a + b) % 2 for a, b in zip(k, beta)) for beta in shifts]
                P = [horner(m, u, v, beta, c) for beta, c in zip(shifts, cnt)]
                J = [i for i, c in enumerate(cnt) if not u <= c <= v]
                assert all(P[i] == z for i in range(W) if i not in J)
                s = len(J)
                H = [[pow(i, h, p) for i in range(W)] for h in range(s)]
                x = [rng.randrange(p) for _ in range(W)]
                Px = [a * b % p for a, b in zip(P, x)]
                syn = [(sum(h * a for h, a in zip(row, Px)) - z * sum(h * a for h, a in zip(row, x))) % p
                       for row in H]
                eJ = solve([[H[h][i] for i in J] for h in range(s)], syn) if s else []
                assert eJ == [(P[i] - z) * x[i] % p for i in J]
                HJT = [[H[h][i] for h in range(s)] for i in J]
                for rho in (2, 3):
                    if rho == 2:
                        rhs = [e * pow(P[i] - z, -1, p) % p if P[i] != z else 0 for i, e in zip(J, eJ)]
                    else:
                        rhs = [-(P[i] + 2 * z) * pow(2, -1, p) * e % p for i, e in zip(J, eJ)]
                    a = solve(HJT, rhs) if s else []
                    Z = [sum(H[h][i] * a[h] for h in range(s)) % p for i in range(W)]
                    if rho == 2:
                        out = [(Px[i] - P[i] * Z[i] + z * Z[i]) % p for i in range(W)]
                    else:
                        half = pow(2, -1, p)
                        out = [(3 * half * Px[i] - P[i] * (P[i] * Px[i] * half + Z[i]) + z * Z[i]) % p
                               for i in range(W)]
                    assert out == [z * a % p for a in x]
                    checks += 1
                if any(Px[i] != z * x[i] % p for i in range(W)):
                    unrepaired_fail += 1
                a = solve(HJT, eJ) if s else []            # rho = 2 with the division skipped
                Z = [sum(H[h][i] * a[h] for h in range(s)) % p for i in range(W)]
                if any((Px[i] - P[i] * Z[i] + z * Z[i] - z * x[i]) % p for i in range(W)):
                    skipped_div_fail += 1
print("toy repairs ok:", checks, "checks; controls failing as expected: no repair", unrepaired_fail,
      "cases, no division", skipped_div_fail, "cases")
assert unrepaired_fail and skipped_div_fail
