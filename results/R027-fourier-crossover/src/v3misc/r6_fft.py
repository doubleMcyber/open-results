# R6 item 1: distributed FFT, words across one bisection cut.
# Baseline: Koopman and Bisseling, arXiv 2203.11795, Algorithms 2.2 / 2.3 (one all-to-all, cyclic to cyclic).
# Simulates the algorithm per processor in d dimensions, checks the output against numpy.fft.fftn, and counts
# the elements that cross a cut splitting the processors in half. Lower bound for ANY linear algorithm
# (the construction is one): words across the cut in direction A -> B >= rank F[out_B, in_A] >= |A||B|/N.
# Run: python3 -I r6_fft.py. Writes r6_fft.json.
import json, itertools
import numpy as np

rng = np.random.default_rng(20261127)


def simulate(ns, ps):
    d = len(ns)
    X = rng.standard_normal(ns) + 1j * rng.standard_normal(ns)
    procs = list(itertools.product(*[range(p) for p in ps]))
    loc = [n // p for n, p in zip(ns, ps)]
    # cyclic distribution: x^(s)[i] = X[s + i p]
    xs = {s: X[tuple(slice(s[l], None, ps[l]) for l in range(d))].copy() for s in procs}
    # Superstep 0: local F_{n/p} and twiddles omega_n^{i s}
    for s in procs:
        xs[s] = np.fft.fftn(xs[s])
        for l in range(d):
            i = np.arange(loc[l]).reshape([-1 if t == l else 1 for t in range(d)])
            xs[s] = xs[s] * np.exp(-2j * np.pi * i * s[l] / ns[l])
    # Superstep 1: x^(s)(k : p : n/p) -> P(k) as y^(k)(s n/p^2 : (s+1) n/p^2 - 1)
    ys = {s: np.zeros(loc, complex) for s in procs}
    sent = {}
    for s in procs:
        for k in procs:
            src = tuple(slice(k[l], None, ps[l]) for l in range(d))
            dst = tuple(slice(s[l] * ns[l] // ps[l] ** 2, (s[l] + 1) * ns[l] // ps[l] ** 2) for l in range(d))
            blk = xs[s][src]
            ys[k][dst] = blk
            sent[(s, k)] = blk.size
    # Superstep 2: F_p on y^(s)(t : n/p^2 : n/p) for every t
    for s in procs:
        for t in itertools.product(*[range(ns[l] // ps[l] ** 2) for l in range(d)]):
            sl = tuple(slice(t[l], None, ns[l] // ps[l] ** 2) for l in range(d))
            ys[s][sl] = np.fft.fftn(ys[s][sl])
    Y = np.zeros(ns, complex)
    for s in procs:
        Y[tuple(slice(s[l], None, ps[l]) for l in range(d))] = ys[s]
    err = float(np.max(np.abs(Y - np.fft.fftn(X))) / np.max(np.abs(np.fft.fftn(X))))
    # cut: processors with s_0 < p_0/2 form side A
    A = [s for s in procs if s[0] < ps[0] // 2]
    Bs = [s for s in procs if s[0] >= ps[0] // 2]
    a2b = sum(sent[(s, k)] for s in A for k in Bs)
    b2a = sum(sent[(s, k)] for s in Bs for k in A)
    # rank of the block of the unitary DFT from inputs on A to outputs on B (same cyclic rule both sides)
    N = int(np.prod(ns))
    idx = np.array(list(itertools.product(*[range(n) for n in ns])))
    onA = idx[:, 0] % ps[0] < ps[0] // 2
    Fm = np.ones((N, N), complex)
    for l in range(d):
        Fm = Fm * np.exp(-2j * np.pi * np.outer(idx[:, l], idx[:, l]) / ns[l])
    Fm /= np.sqrt(N)
    blk = Fm[np.ix_(~onA, onA)]
    sv = np.linalg.svd(blk, compute_uv=False)
    rank = int(np.sum(sv > 1e-9 * sv[0]))
    nA, nB = int(onA.sum()), int((~onA).sum())
    return {"ns": ns, "ps": ps, "N": N, "rel_err_vs_numpy": err, "words_A_to_B": a2b, "words_B_to_A": b2a,
            "rank_F_outB_inA": rank, "frobenius_bound_|A||B|/N": nA * nB / N,
            "baseline_meets_lower_bound": a2b == rank}


res = {"cost_model": "complex words crossing one processor bisection (16 bytes each at complex128)",
       "runs": [simulate((64,), (4,)), simulate((16, 16), (4, 2)), simulate((4, 4, 4), (2, 2, 1)),
                simulate((8, 8, 8), (2, 2, 2))]}
for r in res["runs"]:
    print(r)
json.dump(res, open("r6_fft.json", "w"), indent=1)
