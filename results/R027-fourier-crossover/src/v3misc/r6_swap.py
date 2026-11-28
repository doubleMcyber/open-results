# R6 item 4: swap corollary (repair.tex 266-301) for out-of-core transposes, counted in passes.
# Checks:
#  (1) exact: over F_3 (m = 2) and F_5 (m = 3), the P2 predictor with the full window [0, m] gives
#      p_beta(C_beta) = Q_1...Q_m as matrices for every shift beta (single-bit field swaps);
#  (2) S_min(m): least number of pencil stages for an exact product under the corollary's table bound
#      2s <= W/m^3 (repair.tex 276-278), with s/W = t = tail mass of c outside the window (v3A NOTES),
#      stages = D for the full window (no table) and >= 2D with a repair (rho >= 2), m = 2..20
#      (N <= 2^40 and 2 * sum of field lengths <= 40 give m <= 20);
#  (3) a small external-memory simulator (AV model, one disk, P = 1): a 64 x 64 transpose with B = 8,
#      M = B^2 + B by tiles, counting block reads and writes, and checking the result.
# Run: python3 -I r6_swap.py. Writes r6_swap.json.
import json, itertools, math
from fractions import Fraction


def swap_perm(nbits, a, b):
    return [((i & ~((1 << a) | (1 << b))) | (((i >> a) & 1) << b) | (((i >> b) & 1) << a)) for i in range(1 << nbits)]


def mat_of_perm(pm, q):
    n = len(pm)
    Mx = [[0] * n for _ in range(n)]
    for i, j in enumerate(pm):
        Mx[j][i] = 1
    return Mx


def mm(A, B, q):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) % q for j in range(n)] for i in range(n)]


def lin(coefs, mats, q):
    n = len(mats[0])
    return [[sum(c * Mx[i][j] for c, Mx in zip(coefs, mats)) % q for j in range(n)] for i in range(n)]


def interp(m):
    pts = list(range(m + 1))
    coef = [Fraction(0)] * (m + 1)
    for i, ci in enumerate(pts):
        basis, den = [Fraction(1)], Fraction(1)
        for cj in pts:
            if cj == ci:
                continue
            basis = [Fraction(0)] + basis
            for t in range(len(basis) - 1):
                basis[t] -= cj * basis[t + 1]
            den *= ci - cj
        for t in range(m + 1):
            coef[t] += (-1) ** ci * basis[t] / den
    return coef


def exact_check(m, q, D=None):
    nb = 2 * m
    n = 1 << nb
    Qs = [mat_of_perm(swap_perm(nb, 2 * j, 2 * j + 1), q) for j in range(m)]
    I = [[int(i == j) for j in range(n)] for i in range(n)]
    F = I
    for Qj in Qs:
        F = mm(Qj, F, q)
    g = interp(m if D is None else D)
    gq = [c.numerator * pow(c.denominator, q - 2, q) % q for c in g]
    inv2 = pow(2, q - 2, q)
    bad = 0
    for beta in itertools.product((0, 1), repeat=m):
        s = [(-1) ** bj for bj in beta]
        C = lin([m * inv2 % q] + [(-s[j] * inv2) % q for j in range(m)], [I] + Qs, q)   # (m - sum s_j Q_j)/2
        Pm = [[gq[-1] * I[i][j] % q for j in range(n)] for i in range(n)]
        for c in reversed(gq[:-1]):                                                    # Horner, m stages
            Pm = mm(C, Pm, q)
            Pm = [[(Pm[i][j] + c * I[i][j]) % q for j in range(n)] for i in range(n)]
        sg = (-1) ** sum(beta) % q
        Pm = [[sg * v % q for v in row] for row in Pm]
        bad += Pm != F
    return bad


def s_min(m):
    tot = 2 ** m
    best_rep = None
    for u in range(m + 1):
        for v in range(u, m + 1):
            if (u, v) == (0, m):
                continue
            t = Fraction(sum(math.comb(m, c) for c in range(m + 1) if c < u or c > v), tot)
            if t <= Fraction(1, 2 * m ** 3):
                D = v - u
                if best_rep is None or 2 * D < best_rep:
                    best_rep = 2 * D
    return {"full_window_stages": m, "repair_min_stages": best_rep,
            "S_min": min(m, best_rep) if best_rep is not None else m}


def em_transpose(p, B, M):
    """Tile transpose of a p x p row-major matrix in the AV model; returns (ok, reads, writes, passes)."""
    N = p * p
    disk = list(range(N))                      # value = original index
    out = [None] * N
    reads = writes = 0
    assert M >= B * B + B
    for bi in range(0, p, B):
        for bj in range(0, p, B):
            tile = {}
            for r in range(bi, bi + B):        # B blocks, each one row segment of B records
                reads += 1
                for c in range(bj, bj + B):
                    tile[(r, c)] = disk[r * p + c]
            for c in range(bj, bj + B):
                writes += 1
                for r in range(bi, bi + B):
                    out[c * p + r] = tile[(r, c)]
    ok = all(out[c * p + r] == r * p + c for r in range(p) for c in range(p))
    return ok, reads, writes, (reads + writes) / (2 * N / B)


res = {"cost_model": "passes over the data in the Aggarwal-Vitter model (one pass = N/B block reads and N/B "
                     "block writes); a pencil stage needs every entry of the array, so it costs >= 1 pass"}
res["exact_check_F3_m2_mismatched_shifts"] = exact_check(2, 3)
res["exact_check_F5_m3_mismatched_shifts"] = exact_check(3, 5)
res["control_F5_m3_window_0_2_mismatched_shifts_of_8"] = exact_check(3, 5, D=2)
res["S_min"] = {m: s_min(m) for m in range(2, 21)}
ok, rd, wr, passes = em_transpose(64, 8, 72)
res["em_tile_transpose_64x64_B8_M72"] = {"correct": ok, "block_reads": rd, "block_writes": wr, "passes": passes}
rows = []
for m in range(2, 21):
    S = res["S_min"][m]["S_min"]
    rows.append({"m": m, "construction_min_passes": S, "baseline_passes_tall_cache_max": 2,
                 "construction_fewer": S < 1})
res["rows"] = rows
json.dump(res, open("r6_swap.json", "w"), indent=1)
print("F3 m=2 mismatches", res["exact_check_F3_m2_mismatched_shifts"], "F5 m=3", res["exact_check_F5_m3_mismatched_shifts"])
print({m: v["S_min"] for m, v in res["S_min"].items()})
print({m: v["repair_min_stages"] for m, v in res["S_min"].items()})
print(res["em_tile_transpose_64x64_B8_M72"])
