"""R3: CKKS CoeffToSlot. Operation-counting CKKS model, baseline, construction variants.

Model: a ciphertext is a numpy complex vector of n slots with a depth counter.
rot(d): one key switch (KS), no level.  pmul(mask): one level.  add: free.
Scalar row mixing (constants times whole ciphertexts) is free and costs no level
(optimistic for the construction).  A linear map is applied with baby-step giant-step
(BSGS) at one level: KS = |baby offsets - {0}| + |giant offsets - {0}| for the best
power-of-two giant step.  Run: python3 -I fhe.py  (writes fhe.json).
"""
import json, math, itertools, sys
import numpy as np

# ---------------------------------------------------------------- simulator
class Ct:
    def __init__(s, v, lvl=0): s.v = np.asarray(v, dtype=complex); s.lvl = lvl

class Sim:
    def __init__(s, n): s.n = n; s.ks = 0; s.pm = 0
    def rot(s, c, d):
        d %= s.n
        if d == 0: return c
        s.ks += 1; return Ct(np.roll(c.v, -d), c.lvl)      # (rot_d x)[i] = x[i+d]
    def pmul(s, c, m): s.pm += 1; return Ct(c.v * m, c.lvl + 1)
    def add(s, a, b): return Ct(a.v + b.v, max(a.lvl, b.lvl))
    def smul(s, c, a): return Ct(c.v * a, c.lvl)               # free scalar (optimistic)

def diags(M, tol=1e-12):
    n = M.shape[0]; i = np.arange(n)
    return {d: M[i, (i + d) % n] for d in range(n) if np.abs(M[i, (i + d) % n]).max() > tol}

def _mask(D, n):
    if isinstance(D, np.ndarray) and D.dtype == bool: return D
    m = np.zeros(n, bool); m[np.array(sorted(set(int(x) % n for x in D)), dtype=np.int64)] = True; return m

def bsgs_split(D, n):
    """Best power-of-two giant step g; KS = |baby - {0}| + |giant - {0}| (offsets mod n)."""
    d = np.nonzero(_mask(D, n))[0]; best = None; g = 1
    while g <= n:
        nb = len(np.unique(d % g)); ng = len(np.unique(d - d % g))
        ks = nb - (1 if (d % g == 0).any() else 0) + ng - (1 if (d - d % g == 0).any() else 0)
        if best is None or ks < best[0]: best = (ks, g)
        g *= 2
    return best

def bsgs_ks(D, n): return bsgs_split(D, n)[0]

def apply_lin(sim, M, cts_in, cache=None):
    """Apply n x n matrix M to one ciphertext by BSGS, one level."""
    n = sim.n; dg = diags(M); ks, g = bsgs_split(set(dg), n)
    x = cts_in
    baby = sorted({d % g for d in dg}); rb = {b: sim.rot(x, b) for b in baby}
    out = None
    for G in sorted({d - d % g for d in dg}):
        inner = None
        for b in baby:
            d = G + b
            if d in dg:
                t = sim.pmul(rb[b], np.roll(dg[d], G))     # rot_{-G}(mask): plaintext rotation is free
                inner = t if inner is None else sim.add(inner, t)
        if inner is None: continue
        t = sim.rot(inner, G)
        out = t if out is None else sim.add(out, t)
    return out

# ---------------------------------------------------------------- CKKS special FFT
def rotgroup(n): M = 4 * n; return [pow(5, j, M) for j in range(n)]
def U_matrix(n):
    z = np.exp(2j * np.pi / (4 * n)); rg = rotgroup(n)
    return np.array([[z ** ((rg[j] * k) % (4 * n)) for k in range(n)] for j in range(n)])
def bitrev_perm(n):
    b = int(math.log2(n)); return np.array([int(format(i, f'0{b}b')[::-1], 2) for i in range(n)])

def ifft_stages(n):
    """Stages of HEAAN specialIFFT (without the final bit reversal), as matrices, in order."""
    M = 4 * n; rg = rotgroup(n); ksi = np.exp(2j * np.pi * np.arange(M) / M); stages = []
    ln = n
    while ln >= 2:
        A = np.zeros((n, n), complex); lh = ln // 2; lq = 4 * ln
        for i in range(0, n, ln):
            for j in range(lh):
                w = ksi[(lq - rg[j] % lq) * M // lq]
                a, b = i + j, i + j + lh
                A[a, a] += 1; A[a, b] += 1; A[b, a] += w; A[b, b] -= w
        stages.append((lh, A)); ln //= 2
    return stages            # product (last @ ... @ first) / n = bitrev o U^{-1}

def stage_offsets(hs):
    return {sum(e * h for e, h in zip(eps, hs)) for eps in itertools.product((-1, 0, 1), repeat=len(hs))}

def offsets_mask(hs, n):
    m = np.zeros(n, bool); m[0] = True
    for h in hs: m = m | np.roll(m, h) | np.roll(m, -h)
    return m

def interval_ks(n, hs_all):
    k = len(hs_all); c = {}
    for a in range(k):
        for b in range(a + 1, k + 1): c[(a, b)] = bsgs_ks(offsets_mask(hs_all[a:b], n), n)
    return c

def frontier(n, hs_all):
    """Min total KS for merging the k radix-2 stages into exactly L contiguous groups (DP)."""
    k = len(hs_all); c = interval_ks(n, hs_all); INF = 10 ** 9
    f = [[INF] * (k + 1) for _ in range(k + 1)]; f[0][0] = 0
    for L in range(1, k + 1):
        for b in range(1, k + 1):
            f[L][b] = min((f[L - 1][a] + c[(a, b)] for a in range(b)), default=INF)
    dp = {L: f[L][k] for L in range(1, k + 1)}
    even = {}
    for L in range(1, k + 1):
        sizes = [k // L + (1 if i < k % L else 0) for i in range(L)]; a = 0; t = 0
        for sz in sizes: t += c[(a, a + sz)]; a += sz
        even[L] = t
    return dp, even

def baseline_hs(n):
    hs = []; ln = n
    while ln >= 2: hs.append(ln // 2); ln //= 2
    return hs

# ---------------------------------------------------------------- 16-slot executed checks
def check_baseline(n=16):
    st = ifft_stages(n); U = U_matrix(n); P = bitrev_perm(n)
    target = np.linalg.inv(U)[P]                       # bit-reversed CtS (CKKS convention)
    hs = [h for h, _ in st]; dp, even = frontier(n, hs); res = {}
    rng = np.random.default_rng(1); x = rng.normal(size=n) + 1j * rng.normal(size=n)
    k = len(st)
    for L in range(1, k + 1):
        sizes = [k // L + (1 if i < k % L else 0) for i in range(L)]
        sim = Sim(n); c = Ct(x); a = 0
        for sz in sizes:
            Mg = np.eye(n, dtype=complex)
            for _, A in st[a:a + sz]: Mg = A @ Mg
            if a == 0: Mg = Mg / n
            # structural offsets agree with numeric diagonals
            assert set(diags(Mg)) <= {d % n for d in stage_offsets(hs[a:a + sz])}
            c = apply_lin(sim, Mg, c); a += sz
        err = np.abs(c.v - target @ x).max()
        res[L] = dict(levels=c.lvl, ks_executed=sim.ks, ks_formula_even=even[L], ks_dp=dp[L], max_err=float(err))
        assert err < 1e-9 and sim.ks == even[L] and c.lvl == L
    return res

def check_newton(n=16):
    """Part 3 route (grids.tex Newton factorization): CtS = U^{-1} via V = L Delta^{-1} L^T."""
    z = np.exp(2j * np.pi / (4 * n)); w = z ** 4; q = 1 / w           # V_n(q) = n V_n(w)^{-1}
    U = U_matrix(n); rg = rotgroup(n); t = [(r - 1) // 4 for r in rg]
    Pi = np.zeros((n, n)); Pi[np.arange(n), t] = 1                   # U = Pi V_n(w) D_z
    H = np.ones(n, complex)
    for i in range(1, n): H[i] = H[i - 1] * (1 - q ** i)
    T = np.zeros((n, n), complex)
    for i in range(n):
        for j in range(i + 1): T[i, j] = 1 / H[i - j]
    cdiag = np.array([(-1) ** j * q ** (j * (j - 1) // 2) / H[j] for j in range(n)])
    Vq = np.diag(H) @ T @ np.diag(cdiag) @ T.T @ np.diag(H)
    assert np.abs(Vq - np.array([[q ** (i * j) for j in range(n)] for i in range(n)])).max() < 1e-9
    A1 = np.diag(cdiag) @ T.T @ np.diag(H) @ Pi.T                     # level 1 (permutation absorbed)
    A2 = np.diag(z ** -np.arange(n)) @ np.diag(H) @ T / n             # level 2
    rng = np.random.default_rng(2); x = rng.normal(size=n) + 1j * rng.normal(size=n)
    sim = Sim(n); c = apply_lin(sim, A1, Ct(x)); c = apply_lin(sim, A2, c)
    err = np.abs(c.v - np.linalg.solve(U, x)).max(); assert err < 1e-9
    f = bsgs_ks(set(diags(A1)), n) + bsgs_ks(set(diags(A2)), n)
    assert sim.ks == f
    return dict(levels=c.lvl, ks_executed=sim.ks, ks_formula=f, diag_counts=[len(diags(A1)), len(diags(A2))],
                max_err=float(err))

def wht(n):
    k = int(math.log2(n)); Hm = np.array([[1]])
    for _ in range(k): Hm = np.kron(np.array([[1, 1], [1, -1]]), Hm)
    return Hm.astype(complex)

def check_kernel(n=16, apps=2, W=8, seed=3):
    """Predictor + repair on slots, m = 2 queries, f = 1, axes (x1,x2,y1,y2) = bits (0,1,2,3).
    Target F = Q1 Q2 (the 16-point WHT up to monomial maps, kernel.tex 48-74).
    Window [0,1], linear predictor P_beta = (-1)^|beta| (-1 + sum_j (-1)^beta_j Q_j)."""
    S = wht(n); Si = S / n; bit = lambda v, b: (v >> b) & 1
    qmult = [np.array([(-1) ** (bit(v, j) * bit(v, j + 2)) for v in range(n)]) for j in range(2)]
    Q = [Si @ np.diag(qm) @ S for qm in qmult]; zmul = qmult[0] * qmult[1]; F = Q[0] @ Q[1]
    # target check: F equals (1/4) * phases * WHT with halves exchanged
    betas = [(b1, b2) for b1 in (0, 1) for b2 in (0, 1)]; rowbeta = [betas[i % 4] for i in range(W)]
    pmul_row = [(-1) ** sum(b) * (-1 + sum((-1) ** b[j] * qmult[j] for j in range(2))) for b in rowbeta]
    Pm = [(-1) ** sum(b) * (-np.eye(n) + sum((-1) ** b[j] * Q[j] for j in range(2))) for b in rowbeta]
    exc = np.array([np.abs(pmul_row[i] - zmul) > 1e-9 for i in range(W)])      # W x n
    s = int(exc.sum(0).max()); assert s == W // 4
    nodes = np.exp(2j * np.pi * np.arange(W) / W); Hv = np.array([nodes ** r for r in range(s)])  # s x W
    rng = np.random.default_rng(seed); X = rng.normal(size=(W, n)) + 1j * rng.normal(size=(W, n))
    sim = Sim(n)
    def conv(c, M): return apply_lin(sim, M, c)       # one-level dense conversion (best levels)
    cx = [Ct(X[i]) for i in range(W)]
    def Papply(cs): return [conv(cs[i], Pm[i]) for i in range(W)]
    PX = Papply(cx)
    def rowmix(cs, Mat):
        out = []
        for r in range(Mat.shape[0]):
            acc = None
            for i in range(Mat.shape[1]):
                t = sim.smul(cs[i], Mat[r, i]); acc = t if acc is None else sim.add(acc, t)
            out.append(acc)
        return out
    C1 = rowmix(PX, Hv); C2 = rowmix(cx, Hv)
    hat = [conv(c, S) for c in C1 + C2]                 # 2s forward conversions
    # spectral table: per frequency a (s x 2s) matrix; returns a and z a  (2s rows)
    Tab = np.zeros((n, 2 * s, 2 * s), complex)
    for v in range(n):
        J = [i for i in range(W) if exc[i, v]]; HJ = Hv[:, J]          # s x |J| with |J| = s here
        zz = zmul[v]; p = np.array([pmul_row[i][v] for i in J])
        # e_J = HJ^{-1} (c1 - z c2);  a = HJ^{-T} (e_J * g),  g = 1/(p - z) (2 apps) or D_z(p) (Hermite)
        if apps == 2: g = 1 / (p - zz)
        else: g = np.array([(-(pi + zz) * (pi - zz) * 0 + 1) for pi in p])  # placeholder, set below
        if apps == 4:
            # g(y) = y - y(y^2-1)/2 ; (g(y)-z) = (y-z)^2 Dz(y) ; Dz(y) = -(y+2z)/2 for z = +-1
            g = -(p + 2 * zz) / 2
        Ainv = np.linalg.inv(HJ); Bt = np.linalg.inv(HJ.T)
        M = Bt @ np.diag(g) @ Ainv @ np.hstack([np.eye(s), -zz * np.eye(s)])   # s x 2s
        Tab[v] = np.vstack([M, zz * M])
    # table merged into the first level of the inverse conversion: inverse conversion of
    # sum_r Tab[:,o,r] * hat_r.  Model: per output o, the linear map on the stacked inputs.
    inv = []
    for o in range(2 * s):
        acc = None
        for r in range(2 * s):
            Mo = Si @ np.diag(Tab[:, o, r])            # one level: diag merged into Si's masks
            t = None
            # baby rotations of hat_r are shared across outputs o (hoisting): count once
            t = apply_lin_shared(sim, Mo, hat[r], key=('inv', r))
            acc = t if acc is None else sim.add(acc, t)
        inv.append(acc)
    A1, A2 = inv[:s], inv[s:]
    Z = rowmix(A1, Hv.T); FZ = rowmix(A2, Hv.T)
    PZ = Papply(Z)
    if apps == 2:
        out = [sim.add(sim.add(PX[i], sim.smul(PZ[i], -1)), FZ[i]) for i in range(W)]
    else:
        P2 = Papply(PX); P3 = Papply(P2)
        gX = [sim.add(sim.smul(PX[i], 1.5), sim.smul(P3[i], -0.5)) for i in range(W)]
        out = [sim.add(sim.add(gX[i], sim.smul(PZ[i], -1)), FZ[i]) for i in range(W)]
    err = max(np.abs(out[i].v - F @ X[i]).max() for i in range(W))
    lv = max(o.lvl for o in out)
    ks_stage = bsgs_ks(set(diags(Pm[0])) | set(diags(Pm[1])) | set(diags(Pm[2])) | set(diags(Pm[3])), n)
    ks_stage_rows = sum(bsgs_ks(set(diags(Pm[i])), n) for i in range(W))
    ks_conv = bsgs_ks(set(diags(S)), n)
    shared_inv = sum(len(v) for v in _shared_baby.values()); _shared_baby.clear()
    formula = apps * ks_stage_rows + 2 * s * ks_conv + _inv_formula(n, Si, Tab, s)
    return dict(apps=apps, W=W, s=s, levels=lv, ks_executed=sim.ks, ks_formula=formula,
                ks_per_row=sim.ks / W, ks_stage=ks_stage, ks_conv_1level=ks_conv, max_err=float(err))

_shared_baby = {}
def apply_lin_shared(sim, M, c, key):
    """BSGS where baby-step rotations of an input are hoisted and shared by all outputs."""
    n = sim.n; dg = diags(M)
    if not dg: return Ct(np.zeros(n), c.lvl + 1)
    ks, g = bsgs_split(np.ones(n, bool), n)                 # fixed giant step for sharing
    cache = _shared_baby.setdefault(key, {})
    baby = sorted({d % g for d in dg}); out = None
    for b in baby:
        if b not in cache: cache[b] = sim.rot(c, b)
    for G in sorted({d - d % g for d in dg}):
        inner = None
        for b in baby:
            d = G + b
            if d in dg:
                t = sim.pmul(cache[b], np.roll(dg[d], G)); inner = t if inner is None else sim.add(inner, t)
        if inner is None: continue
        t = sim.rot(inner, G); out = t if out is None else sim.add(out, t)
    return out

def _inv_formula(n, Si, Tab, s):
    g = bsgs_split(np.ones(n, bool), n)[1]; tot = 0
    for r in range(2 * s):
        babies = set()
        for o in range(2 * s):
            dg = diags(Si @ np.diag(Tab[:, o, r]))
            babies |= {d % g for d in dg} - {0}
            tot += len({d - d % g for d in dg} - {0})
        tot += len(babies)
    return tot

# ---------------------------------------------------------------- formulas at 2^12..2^16
def binom_tail_best(m, D):
    pr = [math.comb(m, c) / 2 ** m for c in range(m + 1)]
    return 1 - max(sum(pr[u:u + D + 1]) for u in range(m - D + 1)) if D < m else 0.0

def kernel_proxy(n):
    """Construction on slots, if queries were local (WHT-type) axis operators: best point per level count.
    Queries j=1..m on f-bit axes x_j (bits jf..) and y_j (bits (m+j)f..), 2mf = log2 n.
    2-application repair, Horner predictor of degree D (D stages per application), conversions = slot
    transforms with the baseline's structure at L_S levels, table merged."""
    k = int(math.log2(n)); hs = [2 ** b for b in range(k)]; convdp, _ = frontier(n, hs); pts = []
    for m in range(2, k // 2 + 1):
        if k % (2 * m): continue
        f = k // (2 * m); off = {0}
        rng_f = range(-(2 ** f) + 1, 2 ** f)
        for j in range(m):
            for dx in rng_f:
                for dy in rng_f: off.add(dx * 2 ** (j * f) + dy * 2 ** ((m + j) * f))
        ks_stage = bsgs_ks(off, n)
        for D in range(1, m + 1):
            eps = binom_tail_best(m, D)
            if eps == 0:
                pts.append(dict(m=m, f=f, D=D, eps=0.0, L_S=None, levels=D, ks=D * ks_stage)); continue
            for LS in range(1, k + 1):
                pts.append(dict(m=m, f=f, D=D, eps=eps, L_S=LS, levels=2 * D + 2 * LS,
                                ks=2 * D * ks_stage + 4 * eps * convdp[LS]))
    return pts

def newton_routes(n, base_dp_2n):
    """Part 3 Newton route: (a) both Toeplitz factors dense at one level each;
    (b) each Toeplitz by circulant embedding T = R F_b^-1 Lambda F_b J, b = 2n, so four length-2n
    transforms in sequence (lower bound: diagonals merged, KS of a 2n-slot transform counted once,
    although it needs two n-slot ciphertexts)."""
    dense = 2 * bsgs_ks(np.ones(n, bool), n)
    pts = [dict(variant='newton_dense', levels=2, ks=dense)]
    k2 = len(base_dp_2n)
    for L in range(4, 4 * k2 + 1):
        best = None
        for split in itertools.product(range(1, k2 + 1), repeat=4):
            if sum(split) != L: continue
            v = sum(base_dp_2n[x] for x in split); best = v if best is None or v < best else best
        if best is not None: pts.append(dict(variant='newton_circulant', levels=L, ks=best))
    return pts

def main():
    out = {'model': __doc__.strip(), 'check16': {}}
    out['check16']['baseline'] = check_baseline(16)
    out['check16']['newton'] = check_newton(16)
    out['check16']['kernel_2app'] = check_kernel(16, apps=2)
    out['check16']['kernel_hermite4'] = check_kernel(16, apps=4)
    sizes = {}
    for k in range(12, 17):
        n = 2 ** k; dp, even = frontier(n, baseline_hs(n)); dp2, _ = frontier(2 * n, baseline_hs(2 * n))
        base = {L: dp[L] for L in dp}
        kp = kernel_proxy(n); nw = newton_routes(n, dp2) if k <= 13 else None
        if nw is None:   # cheap closed form for larger n: only the minimum over splits at each L is needed
            nw = [dict(variant='newton_dense', levels=2, ks=2 * bsgs_ks(np.ones(n, bool), n))]
            k2 = k + 1
            from functools import lru_cache
            @lru_cache(None)
            def best(parts, L):
                if parts == 0: return 0 if L == 0 else 10 ** 9
                return min((dp2[x] + best(parts - 1, L - x) for x in range(1, min(k2, L) + 1)), default=10 ** 9)
            for L in range(4, 4 * k2 + 1): nw.append(dict(variant='newton_circulant', levels=L, ks=best(4, L)))
        def dominated(pt):
            # exists a baseline point with fewer levels and no more KS
            return any(Lb < pt['levels'] and base[Lb] <= pt['ks'] for Lb in base)
        def pass_pt(pt):
            return any((pt['ks'] < base[Lb] and pt['levels'] <= Lb) or (pt['levels'] < Lb and pt['ks'] <= base[Lb])
                       for Lb in base)
        kp_front = {}
        for p in kp:
            L = p['levels']
            if L not in kp_front or p['ks'] < kp_front[L]['ks']: kp_front[L] = p
        nw_front = {}
        for p in nw:
            L = p['levels']
            if L not in nw_front or p['ks'] < nw_front[L]['ks']: nw_front[L] = p
        sizes[n] = dict(
            log2_slots=k,
            baseline_ks_by_levels_dp=base, baseline_ks_by_levels_even_split=even,
            library_operating_points={'Lattigo default depth 4': base[4], 'Lattigo LogN15 presets depth 2': base[2],
                                      'OpenFHE example levelBudget 4': base[4]},
            newton_frontier={L: v['ks'] for L, v in sorted(nw_front.items())},
            kernel_proxy_frontier={L: dict(ks=round(v['ks'], 2), m=v['m'], f=v['f'], D=v['D'], eps=round(v['eps'], 4),
                                           L_S=v['L_S']) for L, v in sorted(kp_front.items())},
            newton_all_dominated=all(dominated(p) for p in nw_front.values()),
            newton_any_pass=any(pass_pt(p) for p in nw_front.values()),
            kernel_proxy_all_dominated=all(dominated(p) for p in kp_front.values()),
            kernel_proxy_any_pass=any(pass_pt(p) for p in kp_front.values()),
        )
        print(k, 'base', {L: base[L] for L in (1, 2, 3, 4)}, 'newton min', min(nw_front.items())[1]['ks'],
              'kp L->ks', {L: round(v['ks'], 1) for L, v in sorted(kp_front.items())[:4]},
              'dominated', sizes[n]['newton_all_dominated'], sizes[n]['kernel_proxy_all_dominated'],
              'pass', sizes[n]['newton_any_pass'], sizes[n]['kernel_proxy_any_pass'])
    out['sizes'] = sizes
    json.dump(out, open('fhe.json', 'w'), indent=1, default=str)
    print(json.dumps(out['check16'], indent=1))

if __name__ == '__main__':
    main()
