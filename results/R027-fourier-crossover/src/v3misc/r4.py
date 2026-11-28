# QC29 v3 route R4: predictor alone (rho = 1, P2 Horner in C_beta) as an approximate WHT.
# Certificate, fixed before any number was computed (also in NOTES.md):
#   CERT: relative L2 error ||H~x - Hx|| / ||Hx|| <= 2^-8 on every input x.
#   Weaker check also reported: relative error < 1 (better than returning 0).
# Run: python3 -I r4.py  (numpy float64, seed 20261127). Writes r4.json.
import json, itertools
from fractions import Fraction
import numpy as np

SEED = 20261127
CERT = 2.0 ** -8
M = 6                      # m = 6 queries, 2m = 12 bits, N = 4096
NB = 2 * M
N = 1 << NB
PAIRS = [(2 * j, 2 * j + 1) for j in range(M)]   # query j acts on bits (a_j, b_j)


def flip(y, bit):                                  # acts on the last axis (batched)
    sh = y.shape
    return y.reshape(sh[:-1] + (-1, 2, 1 << bit))[..., ::-1, :].reshape(sh)


def Q(y, j):
    a, b = PAIRS[j]
    xa, xb = flip(y, a), flip(y, b)
    return 0.5 * (y + xa + xb - flip(xa, b))


def F(y):
    for j in range(M):
        y = Q(y, j)
    return y


idx = np.arange(N)
bits = (idx[:, None] >> np.arange(NB)) & 1
Dsign = np.where(sum(bits[:, a] * bits[:, b] for a, b in PAIRS) % 2 == 1, -1.0, 1.0)
perm = idx.copy()                                   # swap a_j <-> b_j bits
for a, b in PAIRS:
    perm = (perm & ~((1 << a) | (1 << b))) | (((perm >> a) & 1) << b) | (((perm >> b) & 1) << a)


def wht(x):                                         # normalized WHT by butterflies
    sh = x.shape
    y = x.copy()
    h = 1
    while h < N:
        y = y.reshape(sh[:-1] + (-1, 2, h))
        y = np.stack([y[..., 0, :] + y[..., 1, :], y[..., 0, :] - y[..., 1, :]], -2).reshape(sh)
        h *= 2
    return y / np.sqrt(N)


def interp_coeffs(u, v):
    """Monomial coefficients (exact) of g of degree <= D = v-u with g(c) = (-1)^c, c = u..v."""
    D = v - u
    pts = list(range(u, v + 1))
    coef = [Fraction(0)] * (D + 1)
    for i, ci in enumerate(pts):
        basis = [Fraction(1)]
        den = Fraction(1)
        for jj, cj in enumerate(pts):
            if jj == i:
                continue
            basis = [Fraction(0)] + basis                    # multiply by (C - cj)
            for t in range(len(basis) - 1):
                basis[t] -= cj * basis[t + 1]
            den *= (ci - cj)
        for t in range(D + 1):
            coef[t] += Fraction((-1) ** ci) * basis[t] / den
    return coef


def predictor(x, beta, u, v):
    """p_beta(C_beta) x by Horner, D = v-u pencil stages."""
    s = [(-1) ** bj for bj in beta]
    sgn = (-1) ** sum(beta)

    def C(y):
        return (M * y - sum(s[j] * Q(y, j) for j in range(M))) / 2

    coef = [float(c) for c in interp_coeffs(u, v)]
    y = coef[-1] * x
    for c in reversed(coef[:-1]):
        y = C(y) + c * x
    return sgn * y


def approx_wht(x, beta, u, v):
    # H = Pi^-1 D F D (checked below); approximate F by the predictor.
    out = np.empty(x.shape)
    out[..., perm] = Dsign * predictor(Dsign * x, beta, u, v)
    return out


def rel(a, b):
    return np.linalg.norm(a - b, axis=-1) / np.linalg.norm(b, axis=-1)


rng = np.random.default_rng(SEED)
G = rng.standard_normal((100, N))
res = {"certificate": "relative L2 error <= 2^-8 on every input (stated before computing)",
       "m": M, "N": N, "seed": SEED}

# identity check H = Pi^-1 D F D and exactness of the full window
x0 = G[0]
Fx = np.empty(N); Fx[perm] = Dsign * F(Dsign * x0)
res["check_H_equals_PiDFD_maxabs"] = float(np.max(np.abs(Fx - wht(x0))))
res["check_full_window_exact_rel"] = float(rel(approx_wht(x0, (0,) * M, 0, M), wht(x0)))

# windows: every (u, v) with 0 <= u <= v <= m
betas = list(itertools.product((0, 1), repeat=M))
Hx = wht(G)
rows = []
for u in range(M + 1):
    for v in range(u, M + 1):
        D = v - u
        per_beta = []
        for beta in betas:
            errs = rel(approx_wht(G, beta, u, v), Hx)
            per_beta.append((float(np.median(errs)), float(min(errs)), float(max(errs)), beta))
        best = min(per_beta)
        beta = best[3]
        # concentrated input: x with D x = Walsh function chi_nu, nu off-window and nearest to it
        conc = None
        if (u, v) != (0, M):
            target_c = v + 1 if v < M else u - 1
            # choose k with |k xor beta| = target_c: flip the first target_c positions of beta
            k = [beta[j] ^ (1 if j < target_c else 0) for j in range(M)]
            nu = 0
            for j, (a, b) in enumerate(PAIRS):
                if k[j]:
                    nu |= (1 << a) | (1 << b)
            chi = np.where(np.bitwise_count(idx & nu) % 2 == 1, -1.0, 1.0) if hasattr(np, "bitwise_count") \
                else np.array([(-1.0) ** bin(i & nu).count("1") for i in idx])
            xc = Dsign * chi / np.sqrt(N)
            conc = {"nu": nu, "count_c": target_c,
                    "rel_err": float(rel(approx_wht(xc, beta, u, v), wht(xc))),
                    "predicted_2^(D+1)": 2.0 ** (D + 1)}
        rows.append({"u": u, "v": v, "D": D, "best_beta": list(beta),
                     "gauss_median_rel_err_best_beta": best[0],
                     "gauss_min_rel_err_best_beta": best[1],
                     "gauss_max_rel_err_best_beta": best[2],
                     "gauss_median_rel_err_worst_beta": max(per_beta)[0],
                     "concentrated": conc,
                     "meets_cert_gauss": best[2] <= CERT,
                     "meets_cert_conc": (conc is None) or conc["rel_err"] <= CERT})
res["windows"] = rows

# cost per entry, widths 2^12..2^15; stage = 7m/4 gates per entry (v3A stage.json "best")
cost = []
for k in range(12, 16):
    opts = []
    for mm in range(2, k // 2 + 1):
        extra = k - 2 * mm                                  # extra bits by butterflies
        for D in range(0, mm + 1):
            opts.append({"m": mm, "extra_butterfly_bits": extra, "D": D,
                         "gates_per_entry": D * Fraction(7 * mm, 4) + extra})
    exact = [o for o in opts if o["D"] == o["m"]]            # full window: the only certified option
    cheap = [o for o in opts if o["D"] == 1]
    best_exact = min(exact, key=lambda o: o["gates_per_entry"])
    best_d1 = min(cheap, key=lambda o: o["gates_per_entry"])
    cost.append({"k": k, "butterfly": k, "sussman": float(Fraction(3 * k, 4) + Fraction(1, 4)),
                 "best_D1": {**best_d1, "gates_per_entry": float(best_d1["gates_per_entry"])},
                 "best_full_window": {**best_exact, "gates_per_entry": float(best_exact["gates_per_entry"])},
                 "D_max_below_butterfly_at_m=k//2": max(
                     [D for D in range(0, k // 2 + 1) if D * Fraction(7 * (k // 2), 4) + (k % 2) < k])})
res["cost"] = cost
both = [r for r in rows if r["meets_cert_gauss"] and r["meets_cert_conc"]]
res["windows_meeting_cert_on_both"] = [(r["u"], r["v"]) for r in both]
json.dump(res, open("r4.json", "w"), indent=1)
print("H=PiDFD maxabs", res["check_H_equals_PiDFD_maxabs"], "full-window rel", res["check_full_window_exact_rel"])
for r in rows:
    c = r["concentrated"]
    print(f"[{r['u']},{r['v']}] D={r['D']} gauss med/max(best beta) {r['gauss_median_rel_err_best_beta']:.3g}/"
          f"{r['gauss_max_rel_err_best_beta']:.3g} conc {c['rel_err'] if c else None}")
for c in cost:
    print(c["k"], "butterfly", c["butterfly"], "sussman", c["sussman"], "D1", c["best_D1"]["gates_per_entry"],
          "full", c["best_full_window"]["gates_per_entry"], "Dmax", c["D_max_below_butterfly_at_m=k//2"])
print("windows meeting cert on both:", res["windows_meeting_cert_on_both"])
