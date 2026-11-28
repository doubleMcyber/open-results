#!/usr/bin/env python3
"""QC29 v3, route R1, track (b), calculator A: realisable cost of one pencil stage.

Stage (one row, P2 Horner step): y_new = sum_j a_j Q_j y + a_h X, on N = 4^m entries,
Q_j = (1/2)(I + X_{a_j} + X_{b_j} - X_{a_j} X_{b_j}), bit a_j = j, bit b_j = m + j.
For P2, a_j = -s_j/2 with s_j = (-1)^{beta_j}.  Every gate au + bv is counted; an output may be
a scaled copy of one value (intro.tex lines 19-23).  Circuits are checked on all 2N basis vectors
(N for y and N for X) with exact rationals.
Run: python3 -I stage.py   (writes stage.json and stage_detail.json)
"""
import heapq
import json
import os
import sys
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
HALF = Fraction(1, 2)


# ---------------------------------------------------------------- circuits
class Circuit:
    """Inputs 0..n_in-1.  Gate g: value = a*val[u] + b*val[v].  Output: (coef, node) or None (zero)."""

    def __init__(self, n_in):
        self.n_in = n_in
        self.gates = []
        self.outputs = []

    def gate(self, a, u, b, v):
        self.gates.append((Fraction(a), u, Fraction(b), v))
        return self.n_in + len(self.gates) - 1

    def lin(self, terms):
        """Sum of (coef, node) terms as a chain of gates; returns (coef, node) or None."""
        terms = [(Fraction(c), n) for c, n in terms if c != 0]
        if not terms:
            return None
        c0, n0 = terms[0]
        if len(terms) == 1:
            return (c0, n0)
        cur = self.gate(c0, n0, terms[1][0], terms[1][1])
        for c, n in terms[2:]:
            cur = self.gate(1, cur, c, n)
        return (Fraction(1), cur)

    def evaluate(self, x):
        val = list(x) + [None] * len(self.gates)
        n = self.n_in
        for g, (a, u, b, v) in enumerate(self.gates):
            val[n + g] = a * val[u] + b * val[v]
        return [Fraction(0) if o is None else o[0] * val[o[1]] for o in self.outputs]


def check(circ, target_cols):
    """target_cols[k] = list of N output values for basis vector e_k (k over all 2N inputs)."""
    n = circ.n_in
    for k in range(n):
        x = [0] * n
        x[k] = Fraction(1)
        if circ.evaluate(x) != target_cols[k]:
            return False
    return True


# ---------------------------------------------------------------- target
def target_columns(m, a, ah, shift=0):
    """Columns of y_new = (sum_j a_j Q_j - shift I) y + ah X, inputs y (0..N-1), X (N..2N-1)."""
    N = 4 ** m
    cols = []
    for k in range(N):
        col = [Fraction(0)] * N
        # Q_j e_k = (1/2)(e_k + e_{k^A} + e_{k^B} - e_{k^A^B})
        col[k] -= shift
        for j in range(m):
            A, B = 1 << j, 1 << (m + j)
            c = a[j] * HALF
            col[k] += c
            col[k ^ A] += c
            col[k ^ B] += c
            col[k ^ A ^ B] -= c
        cols.append(col)
    for k in range(N):
        col = [Fraction(0)] * N
        col[k] = Fraction(ah)
        cols.append(col)
    return cols


def direct_forms(m, a, ah):
    """Output linear forms (dict input -> coef) of the direct form."""
    N = 4 ** m
    forms = []
    for i in range(N):
        f = {}
        def add(var, c):
            f[var] = f.get(var, Fraction(0)) + c
        for j in range(m):
            A, B = 1 << j, 1 << (m + j)
            c = a[j] * HALF
            add(i, c)
            add(i ^ A, c)
            add(i ^ B, c)
            add(i ^ A ^ B, -c)
        add(N + i, Fraction(ah))
        forms.append({k: v for k, v in f.items() if v != 0})
    return forms


# ---------------------------------------------------------------- (b1) per-query kernel
def circuit_b1(m, a, ah):
    """Each Q_j through its own endpoint transforms: kernel (1/2)(-1)^{(x+s)(t'+y)} on bits (A, B)
    = phase (-1)^{st'} . [H on both bits, then swap] . phase (-1)^{xy}, phases and 1/2 folded.
    2N gates per query, then the sum of m query outputs and the Horner term: m N gates."""
    N = 4 ** m
    C = Circuit(2 * N)
    qout = []  # per query: list over entries of (coef, node)
    for j in range(m):
        A, B = 1 << j, 1 << (m + j)
        # input phase: entries with both bits set are negated
        src = [(Fraction(-1) if (i & A and i & B) else Fraction(1), i) for i in range(N)]
        # H along bit A: out[i with A=0] = in[i] + in[i^A], out[i with A=1] = in[i^A] - in[i]
        s1 = [None] * N
        for i in range(N):
            if i & A:
                continue
            (c0, n0), (c1, n1) = src[i], src[i ^ A]
            s1[i] = (Fraction(1), C.gate(c0, n0, c1, n1))
            s1[i ^ A] = (Fraction(1), C.gate(c0, n0, -c1, n1))
        s2 = [None] * N
        for i in range(N):
            if i & B:
                continue
            (c0, n0), (c1, n1) = s1[i], s1[i ^ B]
            s2[i] = (Fraction(1), C.gate(c0, n0, c1, n1))
            s2[i ^ B] = (Fraction(1), C.gate(c0, n0, -c1, n1))
        # s2 at (bitA = p, bitB = q) holds sum_{x,y} (-1)^{x p + y q} in'(x,y).  The kernel needs
        # sum (-1)^{x t' + y s} in', i.e. output (s, t') reads s2 at (p = t', q = s): swap bits.
        out = [None] * N
        for i in range(N):
            s = 1 if i & A else 0
            tp = 1 if i & B else 0
            r = i & ~A & ~B
            if tp:
                r |= A
            if s:
                r |= B
            c, n = s2[r]
            sign = -1 if (s and tp) else 1
            out[i] = (c * sign * HALF, n)
        qout.append(out)
    for i in range(N):
        terms = [(a[j] * qout[j][i][0], qout[j][i][1]) for j in range(m)] + [(Fraction(ah), N + i)]
        C.outputs.append(C.lin(terms))
    return C


# ---------------------------------------------------------------- projector form
def circuit_projector(m, a, ah, shifted):
    """sum_j a_j Q_j = (sum_j a_j) I - (1/2) sum_j a_j P_j, with P_j = v_j v_j^T on pair j,
    v_j(p) = (-1)^{p_A + p_B}.  w_j = (v_j^T (x) I) y costs 3 gates per 4 entries.
    shifted=True drops the identity term (Horner in C - |beta| I, which removes sum_j a_j)."""
    N = 4 ** m
    C = Circuit(2 * N)
    w = []
    for j in range(m):
        A, B = 1 << j, 1 << (m + j)
        wj = {}
        for i in range(N):
            if i & A or i & B:
                continue
            g1 = C.gate(1, i, -1, i ^ A)          # y00 - y10(A)
            g2 = C.gate(1, i ^ A ^ B, -1, i ^ B)  # y11 - y01(B)
            wj[i] = C.gate(1, g1, 1, g2)
        w.append(wj)
    idc = sum(a, Fraction(0))
    for i in range(N):
        terms = []
        if not shifted:
            terms.append((idc, i))
        for j in range(m):
            A, B = 1 << j, 1 << (m + j)
            base = i & ~A & ~B
            sign = -1 if (bool(i & A) ^ bool(i & B)) else 1
            terms.append((-HALF * a[j] * sign, w[j][base]))
        terms.append((Fraction(ah), N + i))
        C.outputs.append(C.lin(terms))
    return C


# ---------------------------------------------------------------- (b2) Paar-style greedy CSE
def paar_cse(forms, n_in):
    """Weighted greedy CSE: repeatedly take the pair (u, v, r) occurring most often, where
    an output holds c*u + c*r*v, and replace it by a new value g = u + r v.  Deterministic ties
    (smallest u, v, r).  Returns a Circuit."""
    forms = [dict(f) for f in forms]
    occ = {}

    def key(f, u, v):
        if u > v:
            u, v = v, u
        return (u, v, f[v] / f[u])

    for o, f in enumerate(forms):
        ks = sorted(f)
        for x in range(len(ks)):
            for y in range(x + 1, len(ks)):
                occ.setdefault(key(f, ks[x], ks[y]), set()).add(o)
    heap = [(-len(s), k) for k, s in occ.items() if len(s) >= 2]
    heapq.heapify(heap)
    C = Circuit(n_in)
    while heap:
        negc, k = heapq.heappop(heap)
        s = occ.get(k)
        if s is None or len(s) != -negc:
            if s is not None and len(s) >= 2:
                heapq.heappush(heap, (-len(s), k))
            continue
        if len(s) < 2:
            continue
        u, v, r = k
        g = C.gate(1, u, r, v)
        for o in sorted(s):
            f = forms[o]
            cu = f[u]
            # remove all pairs of o involving u or v
            for x in (u, v):
                for z in f:
                    if z != x:
                        st = occ.get(key(f, x, z))
                        if st is not None:
                            st.discard(o)
            del f[u]
            del f[v]
            for z in f:
                kk = (z, g, cu / f[z])  # g is the newest node, so z < g
                st = occ.setdefault(kk, set())
                st.add(o)
                if len(st) >= 2:
                    heapq.heappush(heap, (-len(st), kk))
            f[g] = cu
        occ.pop(k, None)
    for f in forms:
        C.outputs.append(C.lin([(c, n) for n, c in sorted(f.items())]))
    return C


# ---------------------------------------------------------------- formulas
def b3_gates_per_entry(m):
    """Paper's free-rectangle sharing at its smallest nontrivial labels, L = 2, q = 2 (D = 2).
    Per label and row, per stage: charged 5m, free 2m + 6, destination sums 2m + 2 (NOTES.md)."""
    return 9 * m + 8


def main():
    detail = {}
    out = {"b1": {}, "b2": {"cse": {}, "rule": "", "extrapolated": {}}, "b3": {}, "best": {}}
    AH = Fraction(3, 7)  # a generic nonzero Horner coefficient

    # explicit circuits at small m, checked exactly
    checked = {}
    for m in (2, 3, 4):
        N = 4 ** m
        rows = {}
        for wt in range(m + 1):  # |beta| = wt; by query symmetry only the weight matters
            a = [Fraction(1, 2) if j < wt else Fraction(-1, 2) for j in range(m)]  # a_j = -s_j/2
            tc = target_columns(m, a, AH)
            c1 = circuit_b1(m, a, AH)
            assert check(c1, tc), ("b1", m, wt)
            cp = circuit_projector(m, a, AH, shifted=False)
            assert check(cp, tc), ("proj", m, wt)
            tcs = target_columns(m, a, AH, shift=sum(a, Fraction(0)))
            cps = circuit_projector(m, a, AH, shifted=True)
            assert check(cps, tcs), ("proj-shift", m, wt)
            cc = paar_cse(direct_forms(m, a, AH), 2 * N)
            assert check(cc, tc), ("cse", m, wt)
            rows[wt] = {"b1": len(c1.gates), "projector": len(cp.gates),
                        "projector_shifted": len(cps.gates), "cse": len(cc.gates),
                        "naive_terms_minus_one": sum(len(f) - 1 for f in direct_forms(m, a, AH))}
            print("m", m, "|beta|", wt, rows[wt], flush=True)
        # generic distinct coefficients
        a = [Fraction(2 * j + 3, 4 * j + 7) for j in range(m)]
        tc = target_columns(m, a, AH)
        cc = paar_cse(direct_forms(m, a, AH), 2 * N)
        assert check(cc, tc), ("cse-generic", m)
        rows["generic"] = {"cse": len(cc.gates)}
        print("m", m, "generic", rows["generic"], flush=True)
        checked[m] = rows
        mn = min(rows[w]["cse"] for w in range(m + 1))
        out["b2"]["cse"][str(m)] = {"gates": mn, "N": N}
    detail["circuits_checked"] = {str(m): {str(k): v for k, v in r.items()} for m, r in checked.items()}

    # b2 extrapolation: chord through the per-entry CSE minima at m = 2 and m = 4
    g = {m: Fraction(out["b2"]["cse"][str(m)]["gates"], 4 ** m) for m in (2, 3, 4)}
    gen = {m: Fraction(checked[m]["generic"]["cse"], 4 ** m) for m in (2, 3, 4)}
    slope = (g[4] - g[2]) / 2
    icpt = g[2] - 2 * slope
    out["b2"]["rule"] = ("gates/N = %s * m + %s, the chord through the CSE minima over |beta| at m = 2 and 4 "
                         "(per entry %s, %s, %s at m = 2, 3, 4; m = 3 lies %s below the chord). Generic "
                         "distinct a_j give %s, %s, %s, exactly 5m/2 + 1. Paar greedy shares only pairs of "
                         "existing terms, so it misses the projector form (7m/4)."
                         % (slope, icpt, g[2], g[3], g[4], slope * 3 + icpt - g[3], gen[2], gen[3], gen[4]))
    for m in range(2, 21):
        out["b2"]["extrapolated"][str(m)] = float(icpt + slope * m)

    for m in range(2, 21):
        out["b1"][str(m)] = 3 * m
        out["b3"][str(m)] = float(b3_gates_per_entry(m))
        cands = {
            "b1 per-query kernel, 3m": Fraction(3 * m),
            "b2 CSE extrapolated": icpt + slope * m,
            "b3 free rectangles L=q=2, 9m+8": Fraction(b3_gates_per_entry(m)),
            "projector form with Horner shift c - |beta|, 7m/4": Fraction(7 * m, 4),
        }
        how = min(cands, key=lambda k: (cands[k], k))
        out["best"][str(m)] = {"gates_per_entry": float(cands[how]), "how": how}
    out["b3"]["formula"] = ("9m + 8 gates per entry of the 2(m+1)-bit work row, paper scheme at L = 2, q = 2 "
                            "(D = 2): charged 5m + free 2m + 6 + destination sums 2m + 2, Horner included")
    # flatten best to the brief's schema {"<m>": float, "how": str}
    best = {k: v["gates_per_entry"] for k, v in out["best"].items()}
    hows = sorted(set(v["how"] for v in out["best"].values()))
    best["how"] = "; ".join(hows) + " (circuit built and checked on all basis vectors at m = 2, 3, 4)"
    out["best"] = best

    # comparison with track (a) budgets at k = 2m
    res = json.load(open(os.path.join(HERE, "results.json")))
    cmp = {}
    for target in ("butterfly", "sussman"):
        for rho in (2, 3):
            for k, rec in res["budget"][target]["rho=%d" % rho].items():
                m = int(k) // 2
                beta = Fraction(rec["beta"])
                bm = Fraction(7 * m, 4)
                cmp["%s rho=%d k=%s" % (target, rho, k)] = {
                    "beta": float(beta), "best": float(bm), "under_budget": bm < beta,
                    "best_over_beta": float(bm / beta)}
    detail["budget_comparison"] = cmp
    for k, v in cmp.items():
        print(k, v)

    with open(os.path.join(HERE, "stage.json"), "w") as fh:
        json.dump(out, fh, indent=1)
    with open(os.path.join(HERE, "stage_detail.json"), "w") as fh:
        json.dump(detail, fh, indent=1)
    print("wrote stage.json, stage_detail.json")


if __name__ == "__main__":
    main()
