#!/usr/bin/env python3
"""Supporting check for NOTES.md (not the G2' toy): exact algebra of the rho = 2, 3, 4 repairs with
predictor P2, per frequency in spectral coordinates, over Q and over F_p (p = 65537), plus an
ordinary-coordinate check that P2 Horner in C_beta equals the spectral predictor.
Run: python3 -I repair_check.py
"""
import random
from fractions import Fraction

P = 65537


class Fp:
    __slots__ = ("v",)

    def __init__(self, v):
        if isinstance(v, Fraction):
            self.v = v.numerator * pow(v.denominator, P - 2, P) % P
        else:
            self.v = int(v) % P

    def _c(self, o):
        return o if isinstance(o, Fp) else Fp(o)

    def __add__(self, o): return Fp(self.v + self._c(o).v)
    __radd__ = __add__
    def __sub__(self, o): return Fp(self.v - self._c(o).v)
    def __rsub__(self, o): return Fp(self._c(o).v - self.v)
    def __mul__(self, o): return Fp(self.v * self._c(o).v)
    __rmul__ = __mul__
    def __truediv__(self, o): return Fp(self.v * pow(self._c(o).v, P - 2, P))
    def __neg__(self): return Fp(-self.v)
    def __pow__(self, e): return Fp(pow(self.v, e, P))
    def __eq__(self, o): return self.v == self._c(o).v
    def __ne__(self, o): return not self == o
    def __hash__(self): return self.v


def interp_sign(u, v, c):
    """Lagrange interpolant of (-1)^x on x = u..v, evaluated at integer c (exact rational)."""
    tot = Fraction(0)
    for x in range(u, v + 1):
        num = Fraction(1)
        for y in range(u, v + 1):
            if y != x:
                num *= Fraction(c - y, x - y)
        tot += (-1) ** x * num
    return tot


def solve(Amat, b, F):
    n = len(b)
    M = [list(Amat[i]) + [b[i]] for i in range(n)]
    for col in range(n):
        piv = next(r for r in range(col, n) if M[r][col] != F(0))
        M[col], M[piv] = M[piv], M[col]
        inv = F(1) / M[col][col]
        M[col] = [x * inv for x in M[col]]
        for r in range(n):
            if r != col and M[r][col] != F(0):
                f = M[r][col]
                M[r] = [x - f * y for x, y in zip(M[r], M[col])]
    return [M[i][n] for i in range(n)]


def run(m, u, v, F, trials, rng):
    W = 2 ** m
    rows = list(range(W))  # row i has shift beta = bits of i
    nodes = [F(i) for i in rows]
    fails = {"rho2": 0, "rho3": 0, "rho4": 0, "norepair": 0, "rho2_nodiv": 0}
    s = sum(1 for b in rows if not (u <= bin(b).count("1") <= v))  # same count at every frequency
    H = [[nodes[i] ** r if r else F(1) for i in rows] for r in range(s)]
    ptab = {}
    for _ in range(trials):
        for k in range(W):  # frequency exponent tuple k_j
            z = F(-1) ** 0 if bin(k).count("1") % 2 == 0 else F(-1)
            c = [bin(k ^ b).count("1") for b in rows]
            p = []
            for i in rows:
                key = (i, c[i])
                if key not in ptab:
                    ptab[key] = (-1) ** bin(i).count("1") * interp_sign(u, v, c[i])
                p.append(F(ptab[key]))
            J = [i for i in rows if not (u <= c[i] <= v)]
            Xh = [F(rng.randrange(-50, 51)) for _ in rows]
            PX = [p[i] * Xh[i] for i in rows]
            if not J:
                ok = all(PX[i] == z * Xh[i] for i in rows)
                for key in ("rho2", "rho3", "rho4"):
                    fails[key] += 0 if ok else 1
                continue
            He = [sum((H[r][i] * PX[i] for i in rows), F(0)) - z * sum((H[r][i] * Xh[i] for i in rows), F(0))
                  for r in range(s)]
            HJ = [[H[r][i] for i in J] for r in range(s)]  # s x s
            eJ = solve(HJ, He, F)
            HJT = [[HJ[r][q] for r in range(s)] for q in range(len(J))]

            def lift(targetJ):
                a = solve(HJT, targetJ, F)
                return [sum((H[r][i] * a[r] for r in range(s)), F(0)) for i in rows]

            # rho = 2: Zhat_i = e_i/(p_i - z) on J (0 where p_i = z), output PX - PZ + FZ
            t2 = [eJ[q] / (p[i] - z) if p[i] != z else F(0) for q, i in enumerate(J)]
            Zh = lift(t2)
            out2 = [PX[i] - p[i] * Zh[i] + z * Zh[i] for i in rows]
            # rho = 2 control with the division skipped
            Zn = lift(list(eJ))
            outn = [PX[i] - p[i] * Zn[i] + z * Zn[i] for i in rows]
            # rho = 3 / 4: Hermite, D_z(y) = -(y + 2z)/2, g(y) = (3y - y^3)/2
            t3 = [(-(p[i] + 2 * z) / 2) * eJ[q] for q, i in enumerate(J)]
            Z3 = lift(t3)
            out3 = [F(Fraction(3, 2)) * PX[i] - p[i] * (p[i] * p[i] * Xh[i] / 2 + Z3[i]) + z * Z3[i] for i in rows]
            g = [(3 * p[i] - p[i] * p[i] * p[i]) / 2 for i in rows]
            out4 = [g[i] * Xh[i] - p[i] * Z3[i] + z * Z3[i] for i in rows]
            want = [z * Xh[i] for i in rows]
            fails["rho2"] += out2 != want
            fails["rho3"] += out3 != want
            fails["rho4"] += out4 != want
            fails["norepair"] += PX != want
            fails["rho2_nodiv"] += outn != want
    return s, fails


def horner_ordinary(m, u, v, rng):
    """Apply P2 Horner in C_beta - |beta| ... directly: C_beta = (m - sum_j s_j Q_j)/2 on 4^m entries,
    polynomial p_beta(c) in monomial form, and compare with the spectral multiplier."""
    N = 4 ** m
    D = v - u
    # monomial coefficients of the interpolant of (-1)^x on u..v (solve Vandermonde exactly)
    pts = list(range(u, v + 1))
    V = [[Fraction(x) ** e for e in range(D + 1)] for x in pts]
    coef = solve(V, [Fraction((-1) ** x) for x in pts], Fraction)
    bad = 0
    for beta in range(2 ** m):
        sgn = [(-1) ** ((beta >> j) & 1) for j in range(m)]
        x = [Fraction(rng.randrange(-9, 10)) for _ in range(N)]

        def Capply(y):
            out = [Fraction(m, 2) * t for t in y]
            for j in range(m):
                A, B = 1 << j, 1 << (m + j)
                for i in range(N):
                    q = (y[i] + y[i ^ A] + y[i ^ B] - y[i ^ A ^ B]) / 2
                    out[i] -= Fraction(sgn[j], 2) * q
            return out
        y = [coef[D] * t for t in x]
        for h in range(D - 1, -1, -1):
            y = [a + coef[h] * b for a, b in zip(Capply(y), x)]
        y = [(-1) ** bin(beta).count("1") * t for t in y]

        # spectral: WHT on all 2m bits; frequency nu has k_j = nu_{A_j} * nu_{B_j}
        def wht(a):
            a = list(a)
            h = 1
            while h < N:
                for i in range(N):
                    if not i & h:
                        a[i], a[i | h] = a[i] + a[i | h], a[i] - a[i | h]
                h *= 2
            return a
        xh, yh = wht(x), wht(y)
        for nu in range(N):
            k = sum((((nu >> j) & 1) & ((nu >> (m + j)) & 1)) << j for j in range(m))
            c = bin(k ^ beta).count("1")
            pv = (-1) ** bin(beta).count("1") * interp_sign(u, v, c)
            if yh[nu] != pv * xh[nu]:
                bad += 1
    return bad


def main():
    rng = random.Random(20261127)
    print("P2 Horner in ordinary coordinates vs spectral multiplier (0 = agree):")
    for m, u, v in ((2, 0, 1), (3, 1, 2), (3, 0, 3), (4, 1, 3)):
        print("  m=%d window [%d,%d]: mismatches %d" % (m, u, v, horner_ordinary(m, u, v, rng)))
    print("repair algebra per frequency (failures out of trials * 2^m frequencies):")
    for F, name, cases in ((Fraction, "Q", ((3, 1, 2, 30), (3, 0, 2, 30), (4, 1, 3, 20), (4, 2, 2, 20))),
                           (Fp, "F_p", ((3, 1, 2, 30), (4, 1, 3, 20), (5, 2, 3, 3), (6, 2, 4, 1)))):
        for m, u, v, trials in cases:
            s, fails = run(m, u, v, F, trials, rng)
            print("  %s m=%d [%d,%d] s=%d trials=%d: %s" % (name, m, u, v, s, trials, fails))


if __name__ == "__main__":
    main()
