# R6 item 3: parity of m shared bits (MPC over Z_q, q odd prime, q = 3 mod 4; and FHE).
# Baseline: Catrina and de Hoogh, SCN 2010 (LNCS 6280), Protocol 3.4 Mod2 with Protocol 2.1 PRandBit:
#   one shared random bit (one MulPub, i.e. one secure multiplication with public output) and one Output.
# Construction: (-1)^a for a = sum b_i (linear, free) via an exact polynomial in a on [0, m]
# (P2 predictor with the full window), or any polynomial: degree >= m, so >= ceil(log2 m) multiplications.
# Exact checks: (1) the interpolant of (-1)^a and of a mod 2 on 0..m has degree exactly m over F_q;
# (2) a plaintext simulation of Mod2 with 3-party additive sharing over q = 2^61 - 1, exhaustive for m <= 10,
# counting multiplications; (3) the bit-level bound: parity on {0,1}^m has multilinear degree m.
# Run: python3 -I r6_parity.py. Writes r6_parity.json.
import json, math, random

Q = (1 << 61) - 1
assert Q % 4 == 3
KAPPA = 40
rnd = random.Random(20261127)


def interp_degree(vals, q):
    # Newton forward differences; degree = last index with nonzero difference
    d, deg, cur = [], 0, list(vals)
    for i in range(len(vals)):
        if cur[0] % q:
            deg = i
        cur = [(cur[j + 1] - cur[j]) % q for j in range(len(cur) - 1)]
    return deg


degs = {}
for m in range(1, 65):
    degs[m] = {"sign": interp_degree([(-1) ** a for a in range(m + 1)], Q),
               "mod2": interp_degree([a % 2 for a in range(m + 1)], Q)}
assert all(v["sign"] == m and v["mod2"] == m for m, v in degs.items())


def multilinear_degree_parity(m):
    # Moebius transform of parity over {0,1}^m with integer coefficients; top coefficient nonzero
    f = [bin(x).count("1") % 2 for x in range(1 << m)]
    for i in range(m):
        for x in range(1 << m):
            if x >> i & 1:
                f[x] -= f[x ^ (1 << i)]
    return max(bin(x).count("1") for x in range(1 << m) if f[x] != 0)


mld = {m: multilinear_degree_parity(m) for m in range(1, 11)}
assert all(mld[m] == m for m in mld)


# --- plaintext simulation of Mod2 (Protocol 3.4) with additive sharing among 3 parties ---
class Ctr:
    mul = 0
    opened = 0


def share(x):
    a, b = rnd.randrange(Q), rnd.randrange(Q)
    return [a, b, (x - a - b) % Q]


def open_(sh):
    Ctr.opened += 1
    return sum(sh) % Q


def mulpub(x, y):                    # secure product with public output (one multiplication invocation)
    Ctr.mul += 1
    return (sum(x) * sum(y)) % Q


def prandbit():                      # Protocol 2.1
    while True:
        r = share(rnd.randrange(Q))
        u = mulpub(r, r)
        if u:
            break
    v = pow(pow(u, (Q + 1) // 4, Q), Q - 2, Q)   # v = u^{-(q+1)/4} mod q
    inv2 = pow(2, Q - 2, Q)
    return [((v * ri + (1 if i == 0 else 0)) * inv2) % Q for i, ri in enumerate(r)]


def mod2(a_sh, k):                   # Protocol 3.4 with PRandM(k, 1)
    r0 = prandbit()
    r1 = share(rnd.randrange(1 << (k + KAPPA - 1)))   # PRandInt(k + kappa - 1), free (PRSS)
    c = open_([((1 << (k - 1)) if i == 0 else 0) + a_sh[i] + 2 * r1[i] + r0[i] for i in range(3)])
    c0 = c & 1
    return [((c0 if i == 0 else 0) + r0[i] - 2 * c0 * r0[i]) % Q for i in range(3)]


sim = {}
for m in range(1, 11):
    k = max(1, math.ceil(math.log2(m + 1))) + 1
    bad, Ctr.mul, Ctr.opened = 0, 0, 0
    for x in range(1 << m):
        bits = [share(x >> i & 1) for i in range(m)]
        a = [sum(b[i] for b in bits) % Q for i in range(3)]          # linear, no multiplication
        out = open_(mod2(a, k))
        bad += out != bin(x).count("1") % 2
    runs = 1 << m
    sim[m] = {"mismatches": bad, "mul_per_run": (Ctr.mul) / runs, "openings_per_run_incl_check": Ctr.opened / runs}

rows = []
for m in [2, 3, 4, 8, 16, 64, 1 << 10, 1 << 20, 1 << 40]:
    lb = math.ceil(math.log2(m))
    rows.append({"m": m, "baseline_mults_total": 1, "baseline_mults_online": 0, "baseline_openings": 1,
                 "construction_min_mults": lb, "construction_horner_full_window_mults": m,
                 "construction_fewer": lb < 1})
res = {"cost_model": "secure multiplications (MulPub counted as one) per parity; openings listed",
       "degree_interp_sign_and_mod2_equals_m_for_m_1_to_64_over_F_(2^61-1)": True,
       "multilinear_degree_parity_equals_m_for_m_1_to_10": True,
       "mod2_simulation": sim, "rows": rows,
       "fhe_note": "with plaintext modulus 2 (binary FHE, or GF(2) sharing) parity is a sum: 0 multiplications "
                   "for baseline and construction alike"}
json.dump(res, open("r6_parity.json", "w"), indent=1)
print(json.dumps(sim))
for r in rows:
    print(r)
