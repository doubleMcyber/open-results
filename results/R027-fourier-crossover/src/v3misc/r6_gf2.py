# R6 item 2: GF(2)[x] products. Feasibility of the parameter rule of packing.tex 72-131 in characteristic 2
# at n = 2^T, T = 10..40, under the most favourable reading:
#   * B is any integer >= 3 (the paper's B = C*T with an unspecified absolute C);
#   * the prime list is any set of distinct odd primes p <= B (3 allowed), product > n^2;
#   * ell = 3 (char 2), E = F_2(xi), xi of order lcm(p_i, 3^a) with 3^a the largest 3-power <= 8B,
#     so e = ord of 2 modulo lcm(p_i, 3^a) = lcm(ord_{p_i}(2), 2*3^(a-1));
#   * N = product of the longest prefix with e*N <= n/B; we order the list with the smallest prime first,
#     so a nonempty prefix exists iff e * p_min <= n/B.
# For each B the best list for a given e is every odd prime p <= B with ord_p(2) | e. We enumerate all
# e = lcm(2*3^(a-1), subset of orders) up to the cap n/(3B) by a dictionary DP.
# Also verifies a tiny instance of the packing rule itself (eq. poly:eq:mixed-radix-packing) by exact
# arithmetic: packed product gathers to the ordinary convolution.
# Run: python3 -I r6_gf2.py. Writes r6_gf2.json.
import json, math


def primes_upto(b):
    s = [True] * (b + 1)
    s[0:2] = [False, False]
    for i in range(2, int(b ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = [False] * len(s[i * i::i])
    return [i for i in range(3, b + 1) if s[i]]


def ord2(p):
    k, x = 1, 2 % p
    while x != 1:
        x = x * 2 % p
        k += 1
    return k


def lcm(a, b):
    return a // math.gcd(a, b) * b


EMAX_LOG2 = 46          # enumerate e up to 2^46 / (3B): beyond the T = 40 cap, to measure the shortfall
BMAX = 160


def states_for_B(B):
    a = 0
    while 3 ** (a + 1) <= 8 * B:
        a += 1
    base = 2 * 3 ** (a - 1)
    cap = (1 << EMAX_LOG2) // (3 * B)
    ps = primes_upto(B)
    od = {p: ord2(p) for p in ps}
    states = {base}
    for o in sorted(set(od.values())):
        states |= {lcm(s, o) for s in states if lcm(s, o) <= cap}
    out = []
    for e in states:
        lst = [p for p in ps if e % od[p] == 0]
        if lst:
            out.append((e, sum(math.log2(p) for p in lst), min(lst), len(lst)))
    return base, out


res = {"rule": "packing.tex 72-131, char 2, ell = 3; most favourable reading (any B, any prime list)"}
TS = list(range(10, 41))
best = {T: None for T in TS}          # minimal ratio e * p_min * B / n over lists with product > n^2
min_eB = {T: None for T in TS}        # minimal e * B over lists with product > n^2 and e * p_min * B <= n
for B in [p for p in primes_upto(BMAX)]:
    base, st = states_for_B(B)
    for T in TS:
        for e, lp, pmin, cnt in st:
            if lp > 2 * T:
                ratio = e * pmin * B / 2 ** T
                if ratio <= 1 and (min_eB[T] is None or e * B < min_eB[T]):
                    min_eB[T] = e * B
                if best[T] is None or ratio < best[T]["ratio"]:
                    best[T] = {"B": B, "e": e, "p_min": pmin, "num_primes": cnt, "log2_product": round(lp, 2),
                               "base_3power_order": base, "ratio_e_pmin_B_over_n": ratio, "ratio": ratio}
    print("B", B, "states", len(st), flush=True)
rows = []
for T in TS:
    b = best[T]
    rows.append({"T": T, "feasible": b is not None and b["ratio"] <= 1, "best": b})
    print(T, rows[-1]["feasible"], b, flush=True)
res["search"] = {"B_range": "primes 3..%d (a smaller B with the same primes is never worse)" % BMAX,
                 "e_range": "lcm-closed e up to 2^%d/(3B)" % EMAX_LOG2,
                 "feasible_iff": "ratio = e * p_min * B / n <= 1 with product of list > n^2"}
res["rows"] = rows
res["min_eB_feasible"] = min_eB


# tiny exact check of the packing rule: K = F_2, e = 3 (E = F_8 = F_2[y]/(y^3+y+1)), r = 2, N = 3:
# 8n <= erN = 18 <= 9n gives n = 2; radices E0 = 2, R = 1, U = 2. Product computed in J_r[X]/(X^N-1),
# gathered by index a + E0 b + E0 R j, compared with the ordinary F_2 product. Exhaustive over inputs.
def packing_check(e, r, N, n):
    E0, R, U = (e + 1) // 2, (r + 1) // 2, (N + 1) // 2
    assert E0 * R * U >= n and 8 * n <= e * r * N <= 9 * n
    bad = 0
    for A in range(1 << n):
        for Bv in range(1 << n):
            def pack(v):
                arr = {}
                for i in range(n):
                    if v >> i & 1:
                        a, rest = i % E0, i // E0
                        b, j = rest % R, rest // R
                        arr[(a, b, j)] = 1
                return arr
            pa, pb = pack(A), pack(Bv)
            prod = {}
            for (a1, b1, j1) in pa:
                for (a2, b2, j2) in pb:
                    # raw exponents; the packing guarantees no reduction is needed
                    a, b, j = a1 + a2, b1 + b2, j1 + j2
                    assert a < e and b < r and j < N
                    prod[(a, b, j)] = prod.get((a, b, j), 0) ^ 1
            out = 0
            for (a, b, j), c in prod.items():
                if c:
                    idx = a + E0 * b + E0 * R * j
                    if idx <= 2 * n - 2:
                        out ^= 1 << idx
            ref = 0
            for i in range(n):
                if A >> i & 1:
                    ref ^= Bv << i
            bad += out != ref
    return bad


res["packing_check_mismatches"] = {"e3r2N3n2": packing_check(3, 2, 3, 2), "e6r3N4n8": packing_check(6, 3, 4, 8)}
print("packing check mismatches:", res["packing_check_mismatches"])
json.dump(res, open("r6_gf2.json", "w"), indent=1)


# ---------------- model count: construction against Chen et al. Algorithm 4 ----------------
# Unit: one word-op = one addition or multiplication of 128-bit field elements; an operation on w-bit
# elements counts w/128 (linear scaling, which favours the construction's far larger fields).
# Baseline Cb(L) for an L-bit product (Chen Alg. 4, w = 64, F_2^128, n' = 2L/64 points):
#   3 transforms x (1/2 n' log n' mults + n' log n' adds)   (Chen 3.1: "(1/2) n log n" multiplications;
#   LCH butterfly = 1 mult + 2 adds), n' pointwise products, and (model A) 3 basis conversions bounded above
#   by n' * sum_{j<k} 2^popcount(j) additions (Cantor-basis subspace polynomials); model B drops them.
# Construction lower bound for an n-bit product with axis set S (N = prod S):
#   transforms: 3 x (8n/128) x sum_{p in S} c(p), with erN >= 8n (packing.tex 39-48) and c(p) per point
#   = one radix-3 FFT of the Bluestein length Lp = least 3-power >= 2p (packing.tex 194-200), credited
#   with only ONE length-Lp FFT per line and no chirps: (5/3 adds + 4/3 mults) per point per layer
#   (Chen 3.1: 4 mults per 3-point structure; 5 adds is the char-2 3-point DFT with y2 = y1 + b + c);
#   pointwise: N jet products of L = er >= 8n/N bits each, each charged as Cb(L) (recursive baseline).
#   S ranges over ALL sets of distinct odd primes <= 512 with N <= n / min(eB) (packing.tex 117-121).
def Cb(L, conv=True):
    npts = 2 * L / 64
    if npts < 2:
        return L / 128
    k = math.log2(npts)
    c = 3 * npts * k * 1.5 + npts
    if conv:
        c += 3 * npts * sum(2 ** bin(j).count("1") for j in range(math.ceil(k)))
    return c


def c_axis(p):
    Lp = 1
    while Lp < 2 * p:
        Lp *= 3
    return 3 * Lp * math.log(Lp, 3) / p        # (5/3 + 4/3) * Lp * log3 Lp / p


PR = primes_upto(512)
RES = 32                                         # log2-product bins of width 1/32, product rounded UP


def min_axis_cost_by_bin(maxlog):
    INF = float("inf")
    nb = int(maxlog * RES) + 2
    best = [INF] * nb
    best[0] = 0.0
    for p in PR:
        lp = math.log2(p)
        for b in range(nb - 1, -1, -1):
            if best[b] < INF:
                nbn = min(nb - 1, b + math.ceil(lp * RES))
                v = best[b] + c_axis(p)
                if v < best[nbn]:
                    best[nbn] = v
    return best


cost_rows = []
tab = min_axis_cost_by_bin(40)
for T in range(10, 41):
    n = 2.0 ** T
    if min_eB[T] is None:
        cost_rows.append({"T": T, "infeasible": True})
        continue
    Xcap = n / min_eB[T]                         # N <= n/(eB) (packing.tex 117-121)
    out = {"T": T, "log2_Ncap": math.log2(Xcap)}
    for model, conv in (("A_with_conversion", True), ("B_no_conversion", False)):
        base = Cb(n, conv)
        bestv, arg = None, None
        for b, sc in enumerate(tab):
            if sc == float("inf") or b == 0 or (b - 1) / RES > math.log2(Xcap):
                continue
            N = 2.0 ** (b / RES)
            tot = 3 * (8 * n / 128) * sc + N * Cb(8 * n / N, conv)
            if bestv is None or tot < bestv:
                bestv, arg = tot, (b / RES, sc)
        out[model] = {"baseline_wordops_per_bit": base / n, "construction_min_wordops_per_bit": bestv / n,
                      "ratio": bestv / base, "argmin_log2N": arg[0], "argmin_sum_c": arg[1]}
    cost_rows.append(out)
    print(T, {k: round(v["ratio"], 3) for k, v in out.items() if isinstance(v, dict)},
          "argmin log2N", out["A_with_conversion"]["argmin_log2N"], flush=True)
res["model_count"] = cost_rows
res["min_ratio_over_T"] = {m: min(r[m]["ratio"] for r in cost_rows if m in r) for m in ("A_with_conversion", "B_no_conversion")}
print("min ratio:", res["min_ratio_over_T"])
json.dump(res, open("r6_gf2.json", "w"), indent=1)
