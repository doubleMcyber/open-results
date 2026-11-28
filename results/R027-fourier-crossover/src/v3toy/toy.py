"""QC29 v3 toy (route R1, gate G2'): exact check of the rho=2 and rho=3 repairs with predictor P2.

Run: python3 -I toy.py   (writes toy_out.txt next to this file)

Layout: an array has 4^m entries, index = (x_1..x_m y_1..y_m) as bits, x_1 most significant.
A batch is (B, W, 4^m) with W = 2^m rows, row index = shift beta, beta_1 most significant.
All operators act on the last axis.
"""
import os
import random
import resource
import sys
import time
from fractions import Fraction
from itertools import combinations
from math import comb

import numpy as np

P = 65537
SEED = 20261127
BATCHES_Q = 20  # random rational batches per run in the Fraction version


class Fp:
    name = "F65537"
    dtype = np.int64

    def red(self, a):
        return a % P

    def el(self, n):
        return int(n) % P

    def key(self, row):
        return row.tobytes()

    def eye(self, N):
        return np.eye(N, dtype=np.int64)

    def inv(self, x):
        x = int(x) % P
        if x == 0:
            raise ZeroDivisionError
        return pow(x, P - 2, P)


class Rat:
    name = "Q"
    dtype = object

    def red(self, a):
        return a

    def el(self, n):
        return Fraction(n)

    def key(self, row):
        return tuple(row)

    def eye(self, N):
        return np.array([[Fraction(int(r == c)) for c in range(N)] for r in range(N)], dtype=object)

    def inv(self, x):
        return 1 / Fraction(x)


def popcount(n):
    return bin(n).count("1")


class Setting:
    """Queries and spectral conversion at a given m over a given field."""

    def __init__(self, K, m):
        self.K, self.m, self.W, self.N = K, m, 2 ** m, 4 ** m
        self.half = K.inv(K.el(2))
        n = np.arange(self.N)
        self.perm = []
        for j in range(m):
            mx, my = 1 << (2 * m - 1 - j), 1 << (m - 1 - j)
            self.perm.append((n ^ mx, n ^ my, n ^ mx ^ my))
        # frequency nu = (X, Z): exponent tuple k = X & Z, one bit per query
        self.kfreq = (n >> m) & (n & (self.W - 1))
        self.z = np.array([K.el((-1) ** popcount(int(k))) for k in self.kfreq], dtype=K.dtype)
        self.count = dict(stages=0, apps=0, fwd=0, inv=0)

    def q(self, v, j):
        a, b, c = self.perm[j]
        return self.K.red((v + v[..., a] + v[..., b] - v[..., c]) * self.half)

    def F(self, v):
        for j in reversed(range(self.m)):
            v = self.q(v, j)
        return v

    def wht(self, v):
        shape = v.shape
        h = 1
        while h < self.N:
            w = v.reshape(shape[:-1] + (self.N // (2 * h), 2, h))
            lo, hi = w[..., 0, :], w[..., 1, :]
            v = self.K.red(np.stack((lo + hi, lo - hi), axis=-2)).reshape(shape)
            h *= 2
        return v

    def to_spec(self, v):
        self.count["fwd"] += v.shape[-2]  # rows converted, per batch
        return self.wht(v)

    def from_spec(self, v):
        self.count["inv"] += v.shape[-2]
        return self.K.red(self.wht(v) * self.K.inv(self.K.el(self.N)))


def solve_inverse(K, M):
    n = len(M)
    A = [[K.el(M[r][c]) for c in range(n)] + [K.el(int(r == c)) for c in range(n)] for r in range(n)]
    for c in range(n):
        piv = next(r for r in range(c, n) if A[r][c] != 0)
        A[c], A[piv] = A[piv], A[c]
        f = K.inv(A[c][c])
        A[c] = [K.red(x * f) for x in A[c]]
        for r in range(n):
            if r != c and A[r][c] != 0:
                g = A[r][c]
                A[r] = [K.red(x - g * y) for x, y in zip(A[r], A[c])]
    out = np.array([row[n:] for row in A], dtype=K.dtype)
    check = K.red(np.array(M, dtype=K.dtype) @ out)
    assert np.array_equal(check, np.array([[K.el(int(r == c)) for c in range(n)] for r in range(n)], dtype=K.dtype))
    return out


def interpolate(K, xs, ys):
    """Monomial coefficients (low degree first) of the interpolant through (xs, ys)."""
    coeff = [K.el(0)] * len(xs)
    for i, xi in enumerate(xs):
        basis, den = [K.el(1)], K.el(1)
        for j, xj in enumerate(xs):
            if j == i:
                continue
            nxt = [K.el(0)] * (len(basis) + 1)
            for d, b in enumerate(basis):
                nxt[d] = K.red(nxt[d] - xj * b)
                nxt[d + 1] = K.red(nxt[d + 1] + b)
            basis, den = nxt, K.red(den * (xi - xj))
        f = K.red(K.el(ys[i]) * K.inv(den))
        for d, b in enumerate(basis):
            coeff[d] = K.red(coeff[d] + f * b)
    return coeff


class Run:
    """Predictor P2 and the repairs for one window [u, v].

    narrow = r declares J as the rows outside [u, v - r] while the predictor keeps window [u, v].
    It is used only in the extra test of the branch p_i = z inside J.
    """

    def __init__(self, st, u, v, narrow=0):
        K, m, W = st.K, st.m, st.W
        self.st, self.u, self.v, self.D = st, u, v, v - u
        self.rowsign = [(-1) ** popcount(b) for b in range(W)]
        base = interpolate(K, list(range(u, v + 1)), [(-1) ** c for c in range(u, v + 1)])
        self.a = [np.array([K.el(self.rowsign[b] * base[h]) for b in range(W)], dtype=K.dtype)[:, None]
                  for h in range(self.D + 1)]
        # C_beta = (m - sum_j s_j Q_j) / 2
        self.c0 = K.red(K.el(m) * st.half)
        self.cq = [np.array([K.red(-((-1) ** ((b >> (m - 1 - j)) & 1)) * st.half) for b in range(W)],
                            dtype=K.dtype)[:, None] for j in range(m)]

        def p_of(b, c):
            val = K.el(0)
            for h in reversed(range(self.D + 1)):
                val = K.red(val * c + self.a[h][b, 0])
            return K.el(val)

        for b in range(W):
            for c in range(u, v + 1):
                assert p_of(b, c) == K.el((-1) ** (c + popcount(b)))

        # per exponent tuple k: the bad set J, predictor multipliers, target z
        self.freq = []
        sizes = []
        for k in range(W):
            cs = [popcount(k ^ b) for b in range(W)]
            J = [b for b in range(W) if not (u <= cs[b] <= v - narrow)]
            z = K.el((-1) ** popcount(k))
            pm = [p_of(b, cs[b]) for b in range(W)]
            assert all(pm[b] == z for b in range(W) if b not in J)
            self.freq.append((J, pm, z, np.nonzero(st.kfreq == k)[0]))
            sizes.append(len(J))
        self.s = max(sizes)
        tail = sum(comb(m, c) for c in range(m + 1) if not (u <= c <= v - narrow))
        assert min(sizes) == self.s == tail, (sizes, tail)  # W = 2^m, so tail * W / 2^m = tail
        self.pz_in_J = sum(1 for J, pm, z, idx in self.freq for b in J if pm[b] == z) * (st.N // st.W)

        # s x W Vandermonde on the distinct nodes 1..W
        self.H = np.array([[K.el(pow(i + 1, r)) for i in range(W)] for r in range(self.s)],
                          dtype=K.dtype).reshape(self.s, W)
        self.tables = {}

    def pencil_stage(self, R, X, a_h):
        st, K = self.st, self.st.K
        st.count["stages"] += 1
        out = self.c0 * R + a_h * X
        for j in range(st.m):
            out = out + self.cq[j] * st.q(R, j)
        return K.red(out)

    def predictor(self, X):
        self.st.count["apps"] += 1
        R = self.st.K.red(self.a[self.D] * X)
        for h in reversed(range(self.D)):
            R = self.pencil_stage(R, X, self.a[h])
        return R

    def table(self, mode):
        """For each k the s x s matrix M with a = M (He). mode: 'field', 'hermite', 'nodiv'."""
        if mode in self.tables:
            return self.tables[mode]
        K, s = self.st.K, self.s
        mats = []
        for J, pm, z, _ in self.freq:
            assert len(J) == s
            V = [[self.H[r, i] for i in J] for r in range(s)]  # H_J, square since |J| = s
            Vinv = solve_inverse(K, V)
            fac = []
            for i in J:
                if mode == "field":
                    fac.append(K.el(0) if pm[i] == z else K.inv(pm[i] - z))
                elif mode == "nodiv":
                    fac.append(K.el(1))
                else:  # D_z(y) = -(y + 2z) / 2
                    d = K.red(-(pm[i] + 2 * z) * self.st.half)
                    assert K.red(pm[i] - pm[i] * (pm[i] * pm[i] - 1) * self.st.half - z) == K.red((pm[i] - z) ** 2 * d)
                    fac.append(d)
            fac = np.array(fac, dtype=K.dtype)[:, None]
            eJ_to_Z = K.red(fac * Vinv)  # factor * e_J, with e_J = V^-1 (He)
            M = K.red(Vinv.T @ eJ_to_Z)  # a = V^-T Z_J, so (H^T a) = Z on J
            mats.append(M)
        self.tables[mode] = mats
        return mats

    def lift(self, X, PX, mode):
        """Spectral table on 2s rows: returns ordinary rows Z and FZ."""
        st, K = self.st, self.st.K
        U1 = st.to_spec(K.red(self.H @ PX))
        U0 = st.to_spec(K.red(self.H @ X))
        He = K.red(U1 - st.z * U0)
        a = np.empty_like(He)
        for M, (_, _, _, idx) in zip(self.table(mode), self.freq):
            a[..., idx] = K.red(M @ He[..., idx])
        za = K.red(st.z * a)
        Z = K.red(self.H.T @ st.from_spec(a))
        FZ = K.red(self.H.T @ st.from_spec(za))
        return Z, FZ

    def repair(self, X, rho, mode=None):
        st, K = self.st, self.st.K
        PX = self.predictor(X)
        if self.s == 0:
            return PX
        if rho == 2:
            Z, FZ = self.lift(X, PX, mode or "field")
            return K.red(PX - self.predictor(Z) + FZ)
        Z, FZ = self.lift(X, PX, "hermite")
        P2X = self.predictor(PX)
        if rho == 3:
            inner = self.predictor(K.red(st.half * P2X + Z))
            return K.red(3 * st.half * PX - inner + FZ)
        # rho == 4: g(P)X - PZ + FZ written as in the lemma (cross-check only)
        gPX = K.red(PX - st.half * (self.predictor(P2X) - PX))
        return K.red(gPX - self.predictor(Z) + FZ)


class Log:
    def __init__(self, path):
        self.f = open(path, "w")

    def __call__(self, line):
        print(line, flush=True)
        self.f.write(line + "\n")
        self.f.flush()


def verify_setting(log, K, m, show):
    st = Setting(K, m)
    N = st.N
    I = K.eye(N)
    for j in range(m):
        Qj = st.q(I, j)
        assert np.array_equal(st.q(Qj, j), I)
        D = st.from_spec(st.q(st.wht(I), j))  # symmetric operators: S Q_j S^-1
        diag = np.array([K.el((-1) ** ((int(k) >> (m - 1 - j)) & 1)) for k in st.kfreq], dtype=K.dtype)
        assert np.array_equal(D, K.red(diag[:, None] * I))
    for j, k in combinations(range(m), 2):
        assert np.array_equal(st.q(st.q(I, j), k), st.q(st.q(I, k), j))
    log(f"# verify field={K.name} m={m}: Q_j^2 = I yes; Q_j commute yes; S Q_j S^-1 = diag((-1)^(X_j Z_j)) yes")
    F = st.F(I)
    H = st.wht(I)
    assert np.array_equal(F, F.T)
    # search: H[r, c] = rowscale[r] * F[perm[r], c] * colscale[c], normalised by perm[0] = 0, colscale[0] = 1
    col = [K.red(H[0, c] * F[0, 0] * K.inv(H[0, 0] * F[0, c])) for c in range(N)]
    col = np.array(col, dtype=K.dtype)
    G = K.red(F * col)
    lookup = {}
    for p in range(N):
        lookup[K.key(K.red(G[p] * K.inv(G[p, 0])))] = p
    assert len(lookup) == N
    perm, scale = [], []
    for r in range(N):
        p = lookup[K.key(K.red(H[r] * K.inv(H[r, 0])))]
        c = K.red(H[r, 0] * K.inv(G[p, 0]))
        assert np.array_equal(H[r], K.red(c * G[p]))
        perm.append(p)
        scale.append(c)
    assert sorted(perm) == list(range(N))
    W = 2 ** m
    for r in range(N):  # closed form: H[(a,b), :] = 2^m (-1)^(a.b) F[(b,a), (x,y)] (-1)^(x.y)
        a, b = r >> m, r & (W - 1)
        assert perm[r] == ((b << m) | a)
        assert scale[r] == K.el((2 ** m) * (-1) ** popcount(a & b))
        assert col[r] == K.el((-1) ** popcount(a & b))
    log(f"# monomial field={K.name} m={m}: H[r,c] = {W} * rowsign[r] * F[perm[r],c] * colsign[c] "
        f"verified on all {N}x{N} entries")
    log(f"#   closed form (verified): r=(a,b) -> perm[r]=(b,a), rowsign=(-1)^(a.b), c=(x,y): colsign=(-1)^(x.y)")
    if show:
        sg = lambda t: "".join("+" if t_ == K.el(1) else "-" for t_ in t)
        rs = [K.red(c * K.inv(K.el(W))) for c in scale]
        assert all(t in (K.el(1), K.el(-1)) for t in rs + list(col))
        log(f"#   perm    = {perm}")
        log(f"#   rowsign = {sg(rs)}")
        log(f"#   colsign = {sg(col)}")


def windows(m):
    if m <= 4:
        return [(u, u + D) for D in range(1, m) for u in range(0, m - D + 1)]
    out = []
    for D in (2, 3, 4):
        for u in sorted({(m - D) // 2, (m - D + 1) // 2}):  # both centred windows if m - D is odd
            out.append((u, u + D))
    out.append((0, m))
    return out


def random_batch(K, rng, B, st):
    if K.name == "Q":
        vals = [Fraction(rng.randrange(-P, P), rng.randrange(1, 10)) for _ in range(B * st.W * st.N)]
        return np.array(vals, dtype=object).reshape(B, st.W, st.N)
    return rng.integers(0, P, size=(B, st.W, st.N), dtype=np.int64)


def one_run(log, st, u, v, rho, B, rng):
    run = Run(st, u, v)
    chunk = max(1, min(B, 2 ** 21 // (st.W * st.N)))
    done = wrong = c1 = c2 = cross = 0
    per_batch = None
    while done < B:
        b = min(chunk, B - done)
        X = random_batch(st.K, rng, b, st)
        target = st.F(X)  # query by query, each row
        before = dict(st.count)
        out = run.repair(X, rho)
        used = {key: st.count[key] - before[key] for key in st.count}
        assert per_batch is None or used == per_batch
        per_batch = used
        wrong += int(np.any(out != target, axis=(1, 2)).sum())
        if run.s:
            c1 += int(np.any(run.predictor(X) != target, axis=(1, 2)).sum())
            if rho == 2:
                c2 += int(np.any(run.repair(X, 2, "nodiv") != target, axis=(1, 2)).sum())
            if rho == 3 and done == 0:
                cross = int(np.array_equal(out, run.repair(X, 4)))
        done += b
    expect_apps = rho if run.s else 1
    assert per_batch == dict(stages=expect_apps * run.D, apps=expect_apps, fwd=2 * run.s, inv=2 * run.s), per_batch
    exact = wrong == 0
    if not run.s:
        ctl, detail, ok = "n/a", "full window", exact
    else:
        failed = c1 > 0 and (rho != 2 or c2 > 0)
        ctl = "yes" if failed else "no"
        detail = f"c1_wrong={c1}/{B}" + (f" c2_wrong={c2}/{B}" if rho == 2 else "")
        if rho == 3:
            detail += f" equals_lemma_4app_form={'yes' if cross else 'no'}"
        ok = exact and failed and (rho != 3 or bool(cross))
    log(f"field={st.K.name} m={st.m} u={u} v={v} rho={rho} s={run.s} stages={per_batch['stages']} "
        f"applications={per_batch['apps']} batches={B} exact={'yes' if exact else 'no'} controls_failed={ctl} "
        f"[{detail}; spectral_rows={per_batch['fwd']}fwd+{per_batch['inv']}inv; pz_in_J={run.pz_in_J}]")
    return ok


def extra_pz(log, st, u, v, rho, B, rng):
    """J declared as rows outside [u, v-1], so J holds rows with p_i = z."""
    run = Run(st, u, v, narrow=1)
    assert run.pz_in_J > 0
    X = random_batch(st.K, rng, B, st)
    wrong = int(np.any(run.repair(X, rho) != st.F(X), axis=(1, 2)).sum())
    log(f"# extra p_i=z field={st.K.name} m={st.m} predictor=[{u},{v}] J=outside[{u},{v - 1}] rho={rho} "
        f"s={run.s} pz_in_J={run.pz_in_J} batches={B} exact={'yes' if wrong == 0 else 'no'}")
    return wrong == 0


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    log = Log(os.path.join(here, "toy_out.txt"))
    t0, c0 = time.time(), time.process_time()
    log(f"# QC29 v3 toy; python {sys.version.split()[0]}, numpy {np.__version__}, seed {SEED}")
    log("# s = max over frequencies of rows outside the window; asserted equal at every frequency to the "
        "binomial tail times W")
    log("# stages, applications, spectral_rows are counted as executed, per batch; controls_failed=yes means "
        "each control gave a wrong answer on at least one batch")
    for m in (2, 3, 4, 5, 6):
        verify_setting(log, Fp(), m, show=m in (2, 3))
    for m in (2, 3):
        verify_setting(log, Rat(), m, show=False)

    rng = np.random.default_rng(SEED)
    results = []
    for m in (3, 4, 5, 6):
        st = Setting(Fp(), m)
        for u, v in windows(m):
            for rho in (2, 3):
                results.append(one_run(log, st, u, v, rho, 1000 if m <= 4 else 100, rng))
    qrng = random.Random(SEED)
    st = Setting(Rat(), 3)
    for u, v in windows(3):
        for rho in (2, 3):
            results.append(one_run(log, st, u, v, rho, BATCHES_Q, qrng))
    extras = []
    for m in (3, 4):
        st = Setting(Fp(), m)
        for u, v in windows(m):
            for rho in (2, 3):
                if v - 1 >= u:
                    extras.append(extra_pz(log, st, u, v, rho, 100, rng))
    log(f"# summary: {sum(results)}/{len(results)} runs pass (exact, controls fail where applicable); "
        f"extra p_i=z checks {sum(extras)}/{len(extras)} exact")
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 2 ** 20  # bytes on macOS
    log(f"# wall {time.time() - t0:.1f} s, cpu {time.process_time() - c0:.1f} s, peak rss {peak:.0f} MiB")
    sys.exit(0 if all(results) and all(extras) else 1)


if __name__ == "__main__":
    main()
