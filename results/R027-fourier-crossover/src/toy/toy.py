"""The m = 3 spectral-repair example over F_65537 (l = 2, zeta = -1).

Source: repair.tex 50-62, 88-91, 188-241; kernel.tex 48-74.
A row has 64 entries indexed by bits (x1 x2 x3 y1 y2 y3), x1 most significant.
A frequency nu is (X, Z) in the same layout. A batch is 8 rows.
"""
from itertools import product

p = 65537
M, W, N, s = 3, 8, 64, 2
LOW, HIGH = 1, 2                      # predictor window on the count c
INV2 = pow(2, -1, p)
INV_N = pow(N, -1, p)
KEYS = list(product((0, 1), repeat=M))
SHIFTS = KEYS                         # row i carries shift SHIFTS[i], each once
NODES = list(range(1, W + 1))         # distinct nodes of F_p
H = [[pow(t, r, p) for t in NODES] for r in range(s)]

COUNT = {"P": 0, "forward": 0, "inverse": 0, "query_row": 0}


def butterfly(row):
    """S = D_2^{tensor 6}, unnormalized, radix 2."""
    a = list(row)
    h = 1
    while h < N:
        for start in range(0, N, 2 * h):
            for i in range(start, start + h):
                u, v = a[i], a[i + h]
                a[i], a[i + h] = (u + v) % p, (u - v) % p
        h *= 2
    return a


def unbutterfly(row):
    return [v * INV_N % p for v in butterfly(row)]


def exponents(nu):
    """(k_1, k_2, k_3) with k_j = X_j Z_j."""
    X, Z = nu >> 3, nu & 7
    return tuple((X >> (2 - j)) & (Z >> (2 - j)) & 1 for j in range(M))


K = [exponents(nu) for nu in range(N)]


def query(j, row):
    """Q_{j+1} = S^{-1} diag((-1)^{k_j}) S on one row, in ordinary coordinates."""
    COUNT["query_row"] += 1
    hat = butterfly(row)
    return unbutterfly([-v % p if K[nu][j] else v for nu, v in enumerate(hat)])


# Pencil stage P = A_0 (x) I + sum_j A_j (x) Q_j with diagonal row matrices.
# b_j = I_{j,1} = (1/2)(1 + (-1)^{beta_j - 1} Q_j)         (repair.tex 88-91)
# P_beta = (-1)^{|beta|} (2 sum_j b_j - 3)                 (repair.tex 58-60)
SIGN = [(-1) ** sum(beta) for beta in SHIFTS]
IND_CONST = INV2
IND_LINEAR = [[INV2 * (-1) ** ((beta[j] - 1) % 2) for j in range(M)]
              for beta in SHIFTS]
A0 = [SIGN[i] * (2 * M * IND_CONST - 3) % p for i in range(W)]
A = [[SIGN[i] * 2 * IND_LINEAR[i][j] % p for i in range(W)] for j in range(M)]


def apply_P(batch):
    COUNT["P"] += 1
    out = [[A0[i] * v % p for v in batch[i]] for i in range(W)]
    for j in range(M):
        for i in range(W):
            image = query(j, batch[i])
            out[i] = [(o + A[j][i] * v) % p for o, v in zip(out[i], image)]
    return out


def forward(row):
    """Full-row spectral conversion used by the repair table (counted)."""
    COUNT["forward"] += 1
    return butterfly(row)


def inverse(row):
    COUNT["inverse"] += 1
    return unbutterfly(row)


def combine(matrix, rows):
    """Pointwise linear map: the same row matrix at every index."""
    return [[sum(c * v for c, v in zip(coeffs, column)) % p
             for column in zip(*rows)] for coeffs in matrix]


def transpose(matrix):
    return [list(col) for col in zip(*matrix)]


def count_and_multiplier(i, k):
    """c and p_i for row i at a frequency with exponents k."""
    c = sum((k[j] + SHIFTS[i][j]) % 2 for j in range(M))
    return c, SIGN[i] * (2 * c - 3) % p


def bad_rows(k):
    return [i for i in range(W) if not LOW <= count_and_multiplier(i, k)[0] <= HIGH]


def g(y):
    return (y - INV2 * y * (y * y - 1)) % p


def D(z, y):
    """(g(y) - z) / (y - z)^2, only evaluated at y != z."""
    return (g(y) - z) * pow((y - z) ** 2, -1, p) % p


def solve2(m, rhs):
    (a, b), (c, d) = m
    inv = pow(a * d - b * c, -1, p)
    return [(d * rhs[0] - b * rhs[1]) * inv % p,
            (a * rhs[1] - c * rhs[0]) * inv % p]


def table_matrix(k):
    """The 2s x 2s matrix taking ((HPX)^, (HX)^) to (a, z a); depends on k only."""
    z = (-1) ** sum(k) % p
    J = bad_rows(k)
    assert len(J) == s
    H_J = [[H[r][i] for i in J] for r in range(s)]
    columns = []
    for col in range(2 * s):
        unit = [int(t == col) for t in range(2 * s)]
        He = [(unit[r] - z * unit[s + r]) % p for r in range(s)]
        e_J = solve2(H_J, He)
        rhs = [D(z, count_and_multiplier(i, k)[1]) * e % p for i, e in zip(J, e_J)]
        a = solve2(transpose(H_J), rhs)
        columns.append(a + [z * v % p for v in a])
    return transpose(columns)


TABLES = {k: table_matrix(k) for k in KEYS}


def g_of_P(X):
    """Return (PX, g(P)X) using three applications of P."""
    PX = apply_P(X)
    P3X = apply_P(apply_P(PX))
    gPX = [[(a - INV2 * (c - a)) % p for a, c in zip(ra, rc)]
           for ra, rc in zip(PX, P3X)]
    return PX, gPX


def repaired_product(X):
    """g(P)X - PZ + FZ  (Lemma hermite-repair)."""
    PX, gPX = g_of_P(X)
    hats = [forward(row) for row in combine(H, PX) + combine(H, X)]
    table_out = [[0] * N for _ in range(2 * s)]
    for nu in range(N):
        vec = [row[nu] for row in hats]
        for r, coeffs in enumerate(TABLES[K[nu]]):
            table_out[r][nu] = sum(c * v for c, v in zip(coeffs, vec)) % p
    ordinary = [inverse(row) for row in table_out]
    HT = transpose(H)
    Z = combine(HT, ordinary[:s])
    FZ = combine(HT, ordinary[s:])
    PZ = apply_P(Z)
    return [[(a - b + c) % p for a, b, c in zip(ra, rb, rc)]
            for ra, rb, rc in zip(gPX, PZ, FZ)]
