#!/usr/bin/env python3
"""QC29 v3 route R2: construction-style 16- and 64-point Hadamard codelets.

Run: python3 -I codelet.py            (writes codelet.json, run.log next to this file)

Every circuit is an explicit straight-line program (class SLP). A gate is
(a, u, b, v): value = a*val[u] + b*val[v] with exact rational a, b.
Model G: one per gate, unary scalings free. Model O: the SLP is lowered to an
explicit add/sub/mul program and every instruction counts. All verification is
exact (Fractions) on the lowered or unlowered program. numpy is used only to
search for linear dependencies modulo a prime.
"""
import itertools
import json
import os
import random
import sys
import time
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from heapq import heappush, heappop
from math import gcd

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
SEED = 20261127
P = 2147483647
ONE = Fr(1)
HALF = Fr(1, 2)
T0 = time.time()
LOG = []


def log(*a):
    s = "[%7.1fs] " % (time.time() - T0) + " ".join(str(x) for x in a)
    print(s, flush=True)
    LOG.append(s)


# --------------------------------------------------------------------------
# straight-line programs
class SLP:
    def __init__(self, n):
        self.n = n
        self.gates = []
        self.outputs = []          # list of (coef, node) or None for zero
        self.memo = {}

    def gate(self, a, u, b, v):
        a, b = Fr(a), Fr(b)
        assert a and b and u != v
        if u > v:
            a, u, b, v = b, v, a, u
        key = (u, v, b / a)
        hit = self.memo.get(key)
        if hit is not None:
            node, a0 = hit
            return (a / a0, node)
        node = self.n + len(self.gates)
        self.gates.append((a, u, b, v))
        self.memo[key] = (node, a)
        return (ONE, node)

    def add(self, x, y):
        """x, y are (coef, node) or None; returns (coef, node) or None."""
        if x is None:
            return y
        if y is None:
            return x
        if x[1] == y[1]:
            c = x[0] + y[0]
            return (c, x[1]) if c else None
        return self.gate(x[0], x[1], y[0], y[1])

    def forms(self):
        f = [{i: ONE} for i in range(self.n)]
        for a, u, b, v in self.gates:
            d = {k: a * c for k, c in f[u].items()}
            for k, c in f[v].items():
                t = d.get(k, 0) + b * c
                if t:
                    d[k] = t
                else:
                    d.pop(k, None)
            f.append(d)
        return f

    def matrix(self):
        f = self.forms()
        return [{} if o is None else {k: o[0] * c for k, c in f[o[1]].items()}
                for o in self.outputs]

    def prune(self):
        need = set(o[1] for o in self.outputs if o is not None)
        for i in range(len(self.gates) - 1, -1, -1):
            if self.n + i in need:
                need.add(self.gates[i][1])
                need.add(self.gates[i][3])
        s = SLP(self.n)
        mp = {i: i for i in range(self.n)}
        for i, (a, u, b, v) in enumerate(self.gates):
            if self.n + i in need:
                mp[self.n + i] = s.n + len(s.gates)
                s.gates.append((a, mp[u], b, mp[v]))
        s.outputs = [None if o is None else (o[0], mp[o[1]]) for o in self.outputs]
        return s

    def G(self):
        return len(self.gates)


def inline(dst, piece, inrefs):
    """Append piece to dst; inrefs[i] = (coef, node) of dst or None (zero)."""
    ref = list(inrefs)
    assert len(ref) == piece.n
    for a, u, b, v in piece.gates:
        x, y = ref[u], ref[v]
        x = None if x is None else (a * x[0], x[1])
        y = None if y is None else (b * y[0], y[1])
        ref.append(dst.add(x, y))
    out = []
    for o in piece.outputs:
        if o is None or ref[o[1]] is None:
            out.append(None)
        else:
            c, node = ref[o[1]]
            out.append((o[0] * c, node))
    return out


def modq(c):
    return c.numerator % P * pow(c.denominator, -1, P) % P


def value_number(s):
    """Merge gates whose linear forms agree up to a scalar, then prune.
    Hashing is mod P; the exact check of the final program guards it."""
    d = s.n
    F = np.zeros((s.n + len(s.gates), d), dtype=np.int64)
    F[np.arange(s.n), np.arange(s.n)] = 1
    seen = {}
    ref = []
    for i in range(s.n):
        seen[F[i].tobytes()] = (i, 1)
        ref.append((ONE, i))
    out = SLP(s.n)
    for g, (a, u, b, v) in enumerate(s.gates):
        i = s.n + g
        F[i] = (F[u] * modq(a) % P + F[v] * modq(b) % P) % P
        nz = np.flatnonzero(F[i])
        if len(nz) == 0:
            ref.append(None)
            continue
        lead = int(F[i][nz[0]])
        key = (F[i] * pow(lead, -1, P) % P).tobytes()
        x, y = ref[u], ref[v]
        x = None if x is None else (a * x[0], x[1])
        y = None if y is None else (b * y[0], y[1])
        if key in seen:
            j, lj = seen[key]
            # exact scalar: recover from small rationals
            r = rat_recon(lead * pow(lj, -1, P) % P)
            c, node = ref[j]
            ref.append((r * c, node))
            continue
        seen[key] = (i, lead)
        ref.append(out.add(x, y))
    out.outputs = []
    for o in s.outputs:
        if o is None or ref[o[1]] is None:
            out.outputs.append(None)
        else:
            c, node = ref[o[1]]
            out.outputs.append((o[0] * c, node))
    return out.prune()


def rat_recon(x):
    r0, r1, t0, t1 = P, x, 0, 1
    while r1 > 40000:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        t0, t1 = t1, t0 - q * t1
    return Fr(r1, t1)


# --------------------------------------------------------------------------
# model O: lowering to an explicit add / sub / mul program
def lower_O(s, trials=40, free_scale=False, rng=None):
    rng = rng or random.Random(SEED)
    uses = Counter()
    for a, u, b, v in s.gates:
        uses[(u, abs(a / b))] += 1
        uses[(v, abs(b / a))] += 1
    best = None
    for t in range(trials):
        wires = s.n
        prog = []
        cache = {}
        W = list(range(s.n))
        lam = [ONE] * s.n

        def scaled(w, r):
            nonlocal wires
            if r == 1:
                return w
            if (w, r) not in cache:
                prog.append(("mul", r, w))
                cache[(w, r)] = wires
                wires += 1
            return cache[(w, r)]

        for a, u, b, v in s.gates:
            al, be = a * lam[u], b * lam[v]
            wu, wv = W[u], W[v]
            # variants t%3: lazy scalings, eager scalings, random mixture
            if t % 3 == 1 or (t % 3 == 2 and rng.random() < 0.5):
                if abs(al) != 1:
                    wu, al = scaled(wu, abs(al)), Fr(1 if al > 0 else -1)
                if abs(be) != 1:
                    wv, be = scaled(wv, abs(be)), Fr(1 if be > 0 else -1)
            opts = [(al, wu, be, wv), (be, wv, al, wu)]

            def score(o):
                lead, w1, other, w2 = o
                r = abs(other / lead)
                if r == 1:
                    return (0, 0)
                new = 0 if (w2, r) in cache else 1
                lead_pen = 0 if abs(lead) == 1 else 1
                if t == 0:
                    return (new, lead_pen)
                if t == 1:
                    return (new, lead_pen, -uses[(v, abs(b / a))])
                return (new, rng.random())

            if t >= 2 and rng.random() < 0.15:
                lead, w1, other, w2 = rng.choice(opts)
            else:
                lead, w1, other, w2 = min(opts, key=score)
            r = other / lead
            w2s = scaled(w2, abs(r))
            prog.append(("add" if r > 0 else "sub", w1, w2s))
            W.append(wires)
            lam.append(lead)
            wires += 1
        g = ONE
        if free_scale:
            c = Counter(abs(o[0] * lam[o[1]]) for o in s.outputs if o is not None)
            g = c.most_common(1)[0][0] if c else ONE
        outs = []
        for o in s.outputs:
            if o is None:
                outs.append(None)
                continue
            c = o[0] * lam[o[1]] / g
            w = scaled(W[o[1]], abs(c))
            outs.append((1 if c > 0 else -1, w))
        used = set(w for _, w in (x for x in outs if x is not None))
        kept = []
        for i in range(len(prog) - 1, -1, -1):
            if s.n + i in used:
                kept.append(i)
                ins = prog[i]
                used.update([ins[2]] if ins[0] == "mul" else [ins[1], ins[2]])
        mp = {i: i for i in range(s.n)}
        new = []
        for i in reversed(kept):
            ins = prog[i]
            mp[s.n + i] = s.n + len(new)
            new.append(("mul", ins[1], mp[ins[2]]) if ins[0] == "mul"
                       else (ins[0], mp[ins[1]], mp[ins[2]]))
        prog = new
        outs = [None if x is None else (x[0], mp[x[1]]) for x in outs]
        if best is None or len(prog) < len(best[0]):
            best = (prog, outs, g)
        if len(s.gates) > 1500 and t >= 5:
            break
    prog, outs, g = best
    return {"n": s.n, "prog": prog, "outputs": outs, "scale": g,
            "ops": len(prog),
            "mults": sum(1 for p in prog if p[0] == "mul")}


def exact_check(n, ops, outputs, want, scale=ONE):
    """Run all n basis vectors at once in exact scaled-integer arithmetic.
    ops: (a, u, b, v) with v None for a scaling. outputs: (coef, node) or None."""
    vec = []
    den = []
    mx = []
    for i in range(n):
        e = np.zeros(n, dtype=np.int64)
        e[i] = 1
        vec.append(e)
        den.append(1)
        mx.append(1)
    for a, u, b, v in ops:
        du = a.denominator * den[u]
        if v is None:
            L = du
            ku, kv = a.numerator, 0
        else:
            dv = b.denominator * den[v]
            L = du * dv // gcd(du, dv)
            ku, kv = a.numerator * (L // du), b.numerator * (L // dv)
        bound = abs(ku) * mx[u] + (abs(kv) * mx[v] if v is not None else 0)
        assert bound < 2 ** 62 and L < 2 ** 62, "integer range"
        r = ku * vec[u]
        if v is not None:
            r = r + kv * vec[v]
        g = gcd(int(np.gcd.reduce(r)), L)
        if g > 1:
            r //= g
            L //= g
        vec.append(r)
        den.append(L)
        mx.append(int(np.abs(r).max()))
    assert len(outputs) == len(want)
    for o, w in zip(outputs, want):
        if o is None:
            assert not any(w.values()), "zero output mismatch"
            continue
        c = o[0] * scale
        r, d = vec[o[1]], den[o[1]]
        nz = np.flatnonzero(r)
        assert sorted(int(k) for k in nz) == sorted(k for k, x in w.items() if x), "support"
        for k in nz.tolist():
            assert c.numerator * int(r[k]) * w[k].denominator == w[k].numerator * d * c.denominator, "value"


def check_slp(s, want):
    exact_check(s.n, s.gates, s.outputs, want)


def check_O(o, want):
    ops = []
    for ins in o["prog"]:
        if ins[0] == "mul":
            assert ins[1] not in (1, -1)
            ops.append((Fr(ins[1]), ins[2], None, None))
        else:
            ops.append((ONE, ins[1], ONE if ins[0] == "add" else -ONE, ins[2]))
    exact_check(o["n"], ops, o["outputs"], want, o["scale"])


# --------------------------------------------------------------------------
# greedy common-subexpression elimination (Paar style, pairs (i, j, ratio))
def greedy(s, rows, rng, mode="random"):
    """rows: list of dict node -> coef over existing nodes of s.
    Returns list of (coef, node) or None."""
    rows = [dict(r) for r in rows]
    occ = {}
    heap = []
    depth = defaultdict(int)

    def prio(key):
        i, j, _ = key
        if mode == "random":
            return (rng.random(),)
        if mode == "lex":
            return (max(i, j), min(i, j))
        if mode == "depth":
            return (max(depth[i], depth[j]), rng.random())
        if mode == "unit":
            return (0 if abs(key[2]) == 1 else 1, rng.random())
        if mode == "unitdepth":
            return (0 if abs(key[2]) == 1 else 1, max(depth[i], depth[j]), rng.random())
        raise ValueError(mode)

    pr = {}

    def push(key):
        n = len(occ[key])
        if n >= 2:
            if key not in pr:
                pr[key] = prio(key)
            heappush(heap, (-n, pr[key], key))

    def mk(i, ci, j, cj):
        if i < j:
            return (i, j, cj / ci)
        return (j, i, ci / cj)

    for r, row in enumerate(rows):
        items = list(row.items())
        for x in range(len(items)):
            for y in range(x + 1, len(items)):
                k = mk(items[x][0], items[x][1], items[y][0], items[y][1])
                occ.setdefault(k, set()).add(r)
    for k in occ:
        push(k)
    while heap:
        n, _, key = heappop(heap)
        S = occ.get(key)
        if S is None or len(S) != -n or len(S) < 2:
            continue
        i, j, ratio = key
        c, node = s.gate(ONE, i, ratio, j)
        depth[node] = max(depth[i], depth[j]) + 1
        touched = set()
        for r in sorted(S):
            row = rows[r]
            if i not in row or j not in row or row[j] / row[i] != ratio:
                continue
            ci, cj = row[i], row[j]
            for a, ca in ((i, ci), (j, cj)):
                for b, cb in row.items():
                    if b == a or (a == j and b == i):
                        continue
                    k = mk(a, ca, b, cb)
                    occ[k].discard(r)
                    touched.add(k)
            del row[i], row[j]
            new = ci / c
            if node in row:
                # node already present in the row: merge coefficients
                for b, cb in row.items():
                    if b != node:
                        k = mk(node, row[node], b, cb)
                        occ[k].discard(r)
                        touched.add(k)
                new += row.pop(node)
            if new:
                for b, cb in row.items():
                    k = mk(node, new, b, cb)
                    occ.setdefault(k, set()).add(r)
                    touched.add(k)
                row[node] = new
        occ[key] = set()
        for k in touched:
            if k != key:
                push(k)
    out = []
    for row in rows:
        # finish: first combine equal magnitudes (no multiplications), then the rest
        groups = defaultdict(list)
        for node, c in sorted(row.items(), key=lambda t: (depth[t[0]], t[0])):
            groups[abs(c)].append((c, node))
        parts = []
        for mag in sorted(groups):
            q = groups[mag]
            while len(q) > 1:
                q = [s.add(q[x], q[x + 1]) if x + 1 < len(q) else q[x]
                     for x in range(0, len(q), 2)]
                q = [t for t in q if t is not None]
            parts.extend(q)
        acc = None
        for t in parts:
            acc = s.add(acc, t)
        out.append(acc)
    return out


def greedy_circuit(n, rows, rng, mode="random"):
    s = SLP(n)
    s.outputs = greedy(s, rows, rng, mode)
    return s.prune()


# --------------------------------------------------------------------------
# pool optimiser: smallest generating set among all candidate signals.
# Finds relations h = a*u + b*v (including cancellations) among pooled signals.
def normform(f):
    if not f:
        return None
    k0 = min(f)
    c = f[k0]
    return tuple(sorted((k, v / c) for k, v in f.items()))


def pool_optimise(n, cands, rows, rng, budget=3.0, maxpool=2600):
    # candidates with dictionary=True only contribute signals
    cands = [c.prune() for c in cands if not getattr(c, "dictionary", False)] + \
        [c for c in cands if getattr(c, "dictionary", False)]
    nreal = sum(1 for c in cands if not getattr(c, "dictionary", False))
    cands = sorted(cands[:nreal], key=lambda c: c.G()) + cands[nreal:]
    best = cands[0]
    ids = {}
    forms = []

    def intern(f):
        k = normform(f)
        i = ids.get(k)
        if i is None:
            i = len(forms)
            ids[k] = i
            forms.append(dict(k))
        return i

    for i in range(n):
        intern({i: ONE})
    targets = set()
    for r in rows:
        if r:
            targets.add(normform(r))
    known = set()
    start = None
    for ci, c in enumerate(cands):
        f = c.forms()
        if ci > 0 and len(forms) + c.G() > maxpool:
            continue
        loc = [intern(x) if x else None for x in f]
        for g, (a, u, b, v) in enumerate(c.gates):
            h = loc[c.n + g]
            if h is None or h < n:
                continue
            x, y = loc[u], loc[v]
            if x is not None and y is not None and x != y and h != x and h != y:
                known.add((h, min(x, y), max(x, y)))
        if ci == 0:
            start = set(x for x in loc if x is not None)
    tg = [ids[k] for k in targets]
    N = len(forms)
    F = np.zeros((N, n), dtype=np.int64)
    for i, f in enumerate(forms):
        for k, v in f.items():
            F[i, k] = modq(v)
    w = np.random.default_rng(SEED).integers(1, P, size=(3, n), dtype=np.int64)
    phi = [((F * w[t]) % P).sum(axis=1) % P for t in range(3)]
    # dependencies: for pivot u and coordinate k of u, h_red = h - h_k/u_k * u;
    # h, v lie in a 3-term relation with u when their reductions are proportional.
    deps = set(known)
    t_dep = time.time()
    order = list(range(N))
    rng.shuffle(order)
    for u in order:
        sup = sorted(forms[u])
        if len(sup) > 6:
            sup = sup[:3] + rng.sample(sup[3:], 3)
        for k in sup:
            inv = pow(int(F[u, k]), -1, P)
            col = F[:, k] * inv % P
            r1 = (phi[0] - col * phi[0][u]) % P
            r2 = (phi[1] - col * phi[1][u]) % P
            # projective key r1/r2 via vectorised Fermat inverse
            base = r2.copy()
            res = np.ones_like(r2)
            e = P - 2
            while e:
                if e & 1:
                    res = res * base % P
                base = base * base % P
                e >>= 1
            key = r1 * res % P
            key[r2 == 0] = -1
            key[u] = -2 - u
            o = np.argsort(key, kind="stable")
            ks = key[o]
            eq = np.flatnonzero((ks[1:] == ks[:-1]) & (ks[1:] >= 0))
            if len(eq) == 0:
                continue
            # runs of equal keys
            groups = []
            prev = -5
            for p in eq.tolist():
                if p == prev + 1:
                    groups[-1].append(int(o[p + 1]))
                else:
                    groups.append([int(o[p]), int(o[p + 1])])
                prev = p
            for g in groups:
                if len(g) > 12:
                    g = rng.sample(g, 12)
                for x in range(len(g)):
                    for y in range(x + 1, len(g)):
                        h, v = g[x], g[y]
                        # relation among u, h, v: any one is generated by the others
                        for hh, a, b in ((h, u, v), (v, u, h), (u, h, v)):
                            if hh >= n:
                                deps.add((hh, min(a, b), max(a, b)))
        if time.time() - t_dep > max(4.0, 3 * budget):
            break
    # two projections collide by chance a few times at this pool size, so every
    # relation is re-tested with a third one (solve() then verifies it exactly)
    ph = [[int(x) for x in p] for p in phi]

    def related(h, a, b):
        (x, y, z), (d, e, f), (g, i, j) = [[ph[t][k] for t in range(3)] for k in (h, a, b)]
        return (x * (e * j - f * i) - y * (d * j - f * g) + z * (d * i - e * g)) % P == 0

    by_head = defaultdict(list)
    for h, a, b in sorted(d for d in deps if related(*d)):
        by_head[h].append((a, b))

    def derive(S):
        """closure from inputs using only nodes in S; returns chosen deps in order."""
        use = defaultdict(list)
        for h in S:
            for a, b in by_head.get(h, ()):
                if (a < n or a in S) and (b < n or b in S):
                    use[a].append((h, b))
                    use[b].append((h, a))
        have = [False] * N
        queue = list(range(n))
        for i in queue:
            have[i] = True
        done = {}
        seen_proc = set()
        qi = 0
        while qi < len(queue):
            x = queue[qi]
            qi += 1
            seen_proc.add(x)
            for h, o_ in use.get(x, ()):
                if not have[h] and o_ in seen_proc:
                    have[h] = True
                    done[h] = (x, o_)
                    queue.append(h)
        return done

    def cone(done):
        need = set()
        st = [t for t in tg if t >= n]
        while st:
            x = st.pop()
            if x >= n and x not in need:
                need.add(x)
                st.extend(done[x])
        return need

    def feasible(done):
        return all(t < n or t in done for t in tg)

    def shrink(S):
        done = derive(S)
        if not feasible(done):
            return None
        S = cone(done)
        order = list(S - set(tg))
        rng.shuffle(order)
        for g in order:
            if g not in S:
                continue
            d2 = derive(S - {g})
            if feasible(d2):
                done = d2
                S = cone(done)
        return S

    cur = set(x for x in start if x >= n)
    cur = shrink(cur)
    assert cur is not None
    t1 = time.time()
    extra = list(range(n, N))
    it = 0
    while time.time() - t1 < budget and extra:
        it += 1
        frac = rng.choice([0.05, 0.15, 0.4, 1.0])
        add = set(rng.sample(extra, max(1, int(min(len(extra), 2 * len(cur) + 20) * frac))))
        new = shrink(cur | add)
        if new is not None and len(new) <= len(cur):
            cur = new
    done = derive(cur)
    s = SLP(n)
    ref = {i: (ONE, i) for i in range(n)}   # form of node i = coef * val
    pend = [t for t in done if t in cone(done)]
    for h in pend:                          # insertion order is topological
        a, b = done[h]
        x, y = solve(forms[h], forms[a], forms[b])
        r = s.add((x * ref[a][0], ref[a][1]) if x else None,
                  (y * ref[b][0], ref[b][1]) if y else None)
        ref[h] = r
    outs = []
    for r in rows:
        if not r:
            outs.append(None)
            continue
        i = ids[normform(r)]
        c = r[min(r)]
        outs.append((c * ref[i][0], ref[i][1]))
    s.outputs = outs
    s = s.prune()
    check_matrix(s.matrix(), rows)
    return s if s.G() <= best.G() else best


def solve(h, u, v):
    """exact a, b with h = a u + b v."""
    keys = sorted(set(u) | set(v) | set(h))
    k1 = next(k for k in keys if u.get(k, 0))
    det = None
    for k2 in keys:
        d = u[k1] * v.get(k2, 0) - u.get(k2, 0) * v.get(k1, 0)
        if d:
            det = d
            break
    assert det is not None
    a = (h.get(k1, 0) * v.get(k2, 0) - h.get(k2, 0) * v.get(k1, 0)) / det
    b = (u[k1] * h.get(k2, 0) - u.get(k2, 0) * h.get(k1, 0)) / det
    for k in keys:
        assert a * u.get(k, 0) + b * v.get(k, 0) == h.get(k, 0), "bad relation"
    return a, b


def check_matrix(got, want):
    assert len(got) == len(want)
    for g, w in zip(got, want):
        assert g == {k: v for k, v in w.items() if v}, "circuit mismatch"


# --------------------------------------------------------------------------
# the setting
def parity(x):
    return bin(x).count("1") & 1


def qbits(m, j):
    return (1 << j) | (1 << (m + j))


def Q_row(m, j, x):
    """row x of Q_j = (1/2)(I + X_x + X_y - X_x X_y) on bits (x_j, y_j)."""
    r = {}
    for e, c in ((0, HALF), (1 << j, HALF), (1 << (m + j), HALF), (qbits(m, j), -HALF)):
        r[x ^ e] = c
    return r


def F_matrix(m):
    N = 1 << (2 * m)
    rows = [{x: ONE} for x in range(N)]
    for j in range(m):
        new = []
        for x in range(N):
            d = defaultdict(Fr)
            for y, c in Q_row(m, j, x).items():
                for z, c2 in rows[y].items():
                    d[z] += c * c2
            new.append({k: v for k, v in d.items() if v})
        rows = new
    return rows


def monomial_map(m):
    """F = 2^-m D P H D with D = diag((-1)^{sum x_j y_j}), P swaps x_j, y_j."""
    N = 1 << (2 * m)
    lo = (1 << m) - 1
    F = F_matrix(m)
    D = [(-1) ** parity((s & lo) & (s >> m)) for s in range(N)]
    swap = [((s & lo) << m) | (s >> m) for s in range(N)]
    for s in range(N):
        for t in range(N):
            h = (-1) ** parity(swap[s] & t)
            assert F[s].get(t, 0) == Fr(D[s] * h * D[t], 1 << m)
    return ("F[s,t] = 2^-%d * d(s) * H_%d[sigma(s), t] * d(t), d(s) = (-1)^(sum_j x_j y_j), "
            "sigma swaps x_j and y_j, H_%d[s,t] = (-1)^(s.t); index bits x_j = bit j-1, "
            "y_j = bit m+j-1" % (m, N, N))


# predictor
def interpolant(u, v, sign):
    """coefficients (low first) of the polynomial through (c, sign*(-1)^c), c=u..v."""
    coeffs = [Fr(0)] * (v - u + 1)
    for c in range(u, v + 1):
        num = [ONE]
        den = ONE
        for d in range(u, v + 1):
            if d == c:
                continue
            new = [Fr(0)] * (len(num) + 1)
            for i, a in enumerate(num):
                new[i + 1] += a
                new[i] -= d * a
            num = new
            den *= c - d
        val = sign * (-1) ** c
        for i, a in enumerate(num):
            coeffs[i] += val * a / den
    return coeffs


def peval(p, x):
    r = Fr(0)
    for a in reversed(p):
        r = r * x + a
    return r


def newton(p, deltas):
    """e_0..e_D with p = e0 + (c-d1)(e1 + (c-d2)(... (c-dD) eD))."""
    es = []
    q = list(p)
    for d in deltas:
        # synthetic division of q by (c - d)
        hi = list(reversed(q))
        acc = [hi[0]]
        for a in hi[1:]:
            acc.append(a + d * acc[-1])
        es.append(acc[-1])
        q = list(reversed(acc[:-1]))
    assert len(q) == 1
    es.append(q[0])
    return es


# stage matrix [(C_beta - delta) | rho I] on inputs (W, X) or on X alone (first)
class Stage:
    def __init__(self, m, beta, delta, rho, first):
        self.m, self.beta, self.delta, self.rho, self.first = m, beta, delta, rho, first
        N = 1 << (2 * m)
        self.N = N
        self.n = N if first else 2 * N
        self.key = (m, beta, delta, rho, first)
        rows = []
        for x in range(N):
            d = defaultdict(Fr)
            d[x] += Fr(m, 2) - delta
            for j in range(m):
                s = -1 if (beta >> j) & 1 else 1
                for y, c in Q_row(m, j, x).items():
                    d[y] -= HALF * s * c
            if rho:
                d[x if first else N + x] += rho
            rows.append({k: v for k, v in d.items() if v})
        self.rows = rows

    def structured(self, rng):
        """candidate circuits that use cancellations: block sums, Q_j W, partial sums."""
        m, N, beta = self.m, self.N, self.beta
        alpha = Fr(m, 2) - self.delta
        sg = [-1 if (beta >> j) & 1 else 1 for j in range(m)]
        xoff = 0 if self.first else N
        out = []

        def block_sum(s, j, x):
            e = qbits(m, j)
            b = x & ~e
            a1, a2, a3, a4 = b, b | (1 << j), b | (1 << (m + j)), b | e
            return s.add(s.add((ONE, a1), (ONE, a2)), s.add((ONE, a3), (ONE, a4)))

        def finish(s, rows, mode):
            s.outputs = greedy(s, rows, rng, mode)
            return s.prune()

        def addterm(d, ref, c):
            if ref is not None:
                d[ref[1]] = d.get(ref[1], 0) + c * ref[0]
                if not d[ref[1]]:
                    del d[ref[1]]

        for variant, mode in itertools.product(("T", "U", "R"), ("random", "random", "depth", "unit")):
            if variant == "R" and m < 3:
                continue
            s = SLP(self.n)
            rows = []
            T = [[block_sum(s, j, x) for x in range(N)] for j in range(m)] if variant in "TU" else None
            if variant == "U":
                U = [[s.add((HALF * T[j][x][0], T[j][x][1]), (-ONE, x ^ qbits(m, j)))
                      for x in range(N)] for j in range(m)]
            if variant == "R":
                last = rng.randrange(m)
                others = [j for j in range(m) if j != last]
                sub = []
                for x in range(N):
                    d = defaultdict(Fr)
                    for j in others:
                        for y, c in Q_row(m, j, x).items():
                            d[y] += sg[j] * c
                    sub.append({k: v for k, v in d.items() if v})
                V = greedy(s, sub, rng, mode)
                Tl = [block_sum(s, last, x) for x in range(N)]
                Ul = [s.add((HALF * Tl[x][0], Tl[x][1]), (-ONE, x ^ qbits(m, last)))
                      for x in range(N)]
            for x in range(N):
                d = {}
                if alpha:
                    addterm(d, (ONE, x), alpha)
                if self.rho:
                    addterm(d, (ONE, xoff + x), self.rho)
                if variant == "T":
                    for j in range(m):
                        addterm(d, T[j][x], Fr(-sg[j], 4))
                        addterm(d, (ONE, x ^ qbits(m, j)), Fr(sg[j], 2))
                elif variant == "U":
                    for j in range(m):
                        addterm(d, U[j][x], Fr(-sg[j], 2))
                else:
                    addterm(d, V[x], -HALF)
                    addterm(d, Ul[x], Fr(-sg[last], 2))
                rows.append(d)
            out.append(finish(s, rows, mode))
        return out


STAGE_QUICK = {}
STAGE_BEST = {}


def canonical(st):
    """permute axis pairs so that the negated queries come first."""
    m = st.m
    order = sorted(range(m), key=lambda j: (-((st.beta >> j) & 1), j))
    beta = (1 << bin(st.beta).count("1")) - 1
    if beta == st.beta:
        return st, None

    def perm(x):                      # original index -> canonical index
        y = 0
        for new, old in enumerate(order):
            y |= ((x >> old) & 1) << new
            y |= ((x >> (m + old)) & 1) << (m + new)
        return y
    c = Stage(m, beta, st.delta, st.rho, st.first)
    pm = [perm(x) for x in range(st.N)]
    for x in range(st.N):
        mapped = {(pm[k] if k < st.N else st.N + pm[k - st.N]): v for k, v in st.rows[x].items()}
        assert mapped == c.rows[pm[x]], "pair permutation mismatch"
    return c, pm


def relabel(circ, pm, N):
    s = SLP(circ.n)
    inv = [0] * N
    for x in range(N):
        inv[pm[x]] = x

    def f(i):
        if i < circ.n:
            return inv[i] if i < N else N + inv[i - N]
        return i
    s.gates = [(a, f(u), b, f(v)) for a, u, b, v in circ.gates]
    s.outputs = [None if o is None else (o[0], f(o[1]))
                 for o in (circ.outputs[pm[x]] for x in range(N))]
    return s


def stage_quick(st, rng):
    st = canonical(st)[0]
    if st.key not in STAGE_QUICK:
        modes = ("random", "unit", "depth") + (("lex",) if st.N == 64 else ())
        cs = [greedy_circuit(st.n, st.rows, rng, md) for md in modes]
        STAGE_QUICK[st.key] = (min(c.G() for c in cs),
                               min(lower_O(c, trials=3)["ops"] for c in cs))
    return STAGE_QUICK[st.key]


def stage_best(st, rng):
    """returns list of verified candidate circuits; first is the best G."""
    c0, pm = canonical(st)
    if pm is not None:
        res = [relabel(c, pm, st.N) for c in stage_best(c0, rng)]
        for c in res:
            check_matrix(c.matrix(), st.rows)
        return res
    if st.key in STAGE_BEST:
        return STAGE_BEST[st.key]
    N = st.N
    reps = 60 if N == 16 else 20
    cs = []
    for md in ("random", "unit", "depth", "unitdepth", "lex"):
        for _ in range(reps if md != "lex" else 1):
            cs.append(greedy_circuit(st.n, st.rows, rng, md))
    cs += st.structured(rng)
    cs.sort(key=lambda c: c.G())
    for c in cs:
        check_matrix(c.matrix(), st.rows)
    sel = cs[:8] + cs[-12:]
    budget = 2.0 if N == 16 else 1.0
    if N == 16:
        sel.append(dictionary(st.n, range(16)))
        budget = 6.0
    p = pool_optimise(st.n, sel, st.rows, rng, budget=budget,
                      maxpool=MAXPOOL[N] if N == 16 else 1500)
    res = [p] + sorted(cs, key=lambda c: lower_O(c, trials=3)["ops"])[:2] + cs[:1]
    STAGE_BEST[st.key] = res
    return res


MAXPOOL = {16: 4200, 64: 2600}
DICT = {}


def dictionary(n, idx, wts=None):
    """candidate signals only: every signed partial Walsh sum over a coset of a
    subspace of the 16-point index set (inputs idx of an n-input circuit)."""
    idx = list(idx)
    s = SLP(n)
    level = {}
    for x in range(16):
        level[frozenset([(x, 1)])] = (ONE, idx[x])
    frontier = dict(level)
    for dim in range(4):
        new = {}
        keys = list(frontier)
        for h in range(1, 16):
            for k in keys:
                pts = dict(k)
                shifted = {x ^ h: sg for x, sg in pts.items()}
                if set(shifted) & set(pts) or min(shifted) < min(pts):
                    continue
                other = frozenset(shifted.items())
                if other not in frontier:
                    continue
                for sg in (1, -1):
                    full = dict(pts)
                    full.update({x: sg * c for x, c in shifted.items()})
                    fk = frozenset(full.items())
                    if fk in new:
                        continue
                    a, b = frontier[k], frontier[other]
                    new[fk] = s.add(a, (sg * b[0], b[1]))
        frontier = new
    s.outputs = [(ONE, s.n + i) for i in range(len(s.gates))]
    s.dictionary = True
    return s


def signed_combos(n, k, wts, maxsup=4, limit=1800):
    """candidate signals sum +-w_i c_i with small support (synthesis side)."""
    s = SLP(n)
    prev = {((i, 1),): (wts[i], i) for i in range(k)}
    for size in range(2, maxsup + 1):
        new = {}
        for key, ref in prev.items():
            for j in range(key[-1][0] + 1, k):
                for sg in (1, -1):
                    if len(s.gates) >= limit:
                        break
                    new[key + ((j, sg),)] = s.add(ref, (sg * wts[j], j))
        prev = new
    s.outputs = [(ONE, s.n + i) for i in range(len(s.gates))]
    s.dictionary = True
    return s


def deltas_for(m, beta, u, v):
    """shift choices per Horner step: 0, m/2 (no identity term), the diagonal
    cancelling shift, and window nodes (all of them at m = 2, the ends at m = 3)."""
    s = sum(-1 if (beta >> j) & 1 else 1 for j in range(m))
    nodes = range(u, v + 1) if m == 2 else (u, v)
    cand = [Fr(0), Fr(m, 2), Fr(m, 2) - Fr(s, 4)] + [Fr(c) for c in nodes]
    return sorted(set(cand))


def predictor_stages(m, beta, u, v, deltas, p):
    """list of (Stage) from first to last, and final scale lambda."""
    D = v - u
    es = newton(p, deltas)            # deltas[0] = delta_1 (outermost)
    lam = es[D]
    stages = []
    for h in range(D, 0, -1):
        first = h == D
        stages.append(Stage(m, beta, deltas[h - 1], es[h - 1] / lam, first))
    return stages, lam


def choose_predictor(m, beta, u, v, rng, keep=(1, 1)):
    """cheapest delta sequence by quick greedy, separately for G and O."""
    D = v - u
    p = interpolant(u, v, (-1) ** parity(beta))
    if D == 0:
        return p, [((), [], p[0])]
    allq = []
    for ds in itertools.product(deltas_for(m, beta, u, v), repeat=D):
        stages, lam = predictor_stages(m, beta, u, v, ds, p)
        q = [stage_quick(s, rng) for s in stages]
        tot = (sum(a for a, b in q), sum(b for a, b in q))
        allq.append((tot, ds, stages, lam))
    byg = sorted(allq, key=lambda t: t[0])
    byo = sorted(allq, key=lambda t: (t[0][1], t[0][0]))
    out = []
    # first entry: best quick G; last entry: best quick O
    for _, ds, stages, lam in byg[:keep[0]] + byo[1:keep[1]] + byo[:1]:
        if all(ds != o[0] for o in out):
            out.append((ds, stages, lam))
    if byo[0][1] != out[-1][0]:
        out.append(next(o for o in out if o[0] == byo[0][1]))
    return p, out


def build_predictor(dst, xrefs, stages, lam, pick, rng, inter=None):
    """inline the Horner chain; returns refs of P X."""
    N = len(xrefs)
    if not stages:
        return [(lam, r[1]) if lam == 1 or lam else None for r in xrefs] if all(
            r[0] == 1 for r in xrefs) else [(lam * r[0], r[1]) for r in xrefs]
    W = None
    for st in stages:
        cands = stage_best(st, rng)
        c = cands[0] if pick == "G" else min(cands, key=lambda c: lower_O(c, trials=4)["ops"])
        ins = list(xrefs) if st.first else W + list(xrefs)
        W = inline(dst, c, ins)
        if inter is not None:
            inter.extend(W)
    return [None if r is None else (lam * r[0], r[1]) for r in W]


# --------------------------------------------------------------------------
# pruned transforms
def chi(nu, x):
    return -1 if parity(nu & x) else 1


def pruned_r2(s, vals, bits, wanted):
    """Transform bit by bit. vals: dict (done_freq, rest_x) -> ref.
    wanted: output frequencies (analysis) ; keys keep other bits as position."""
    done = 0
    cur = dict(vals)
    for b in bits:
        done |= 1 << b
        need = set(w & done for w in wanted)
        new = {}
        rests = sorted(set(x & ~(1 << b) for (_, x) in cur))
        prefixes = set((w & done) for w in need)
        for nu in sorted(prefixes):
            old = nu & ~(1 << b)
            sg = -1 if nu >> b & 1 else 1
            for rest in rests:
                a = cur.get((old, rest))
                c = cur.get((old, rest | (1 << b)))
                if c is not None:
                    c = (sg * c[0], c[1])
                r = s.add(a, c)
                if r is not None:
                    new[(nu, rest)] = r
        cur = new
    return cur


def analysis_r2(m, J, bits):
    N = 1 << (2 * m)
    s = SLP(N)
    vals = {(0, x): (ONE, x) for x in range(N)}
    cur = pruned_r2(s, vals, bits, J)
    s.outputs = [cur.get((nu, 0)) for nu in J]
    return s.prune()


def analysis_r4(m, J, order, trick):
    N = 1 << (2 * m)
    s = SLP(N)
    cur = {(0, x): (ONE, x) for x in range(N)}
    done = 0
    for j in order:
        e = qbits(m, j)
        done |= e
        local = [0, 1 << j, 1 << (m + j), e]
        need = defaultdict(list)
        for nu in sorted(set(w & done for w in J)):
            need[nu & ~e].append(nu & e)
        rests = sorted(set(x & ~e for (_, x) in cur))
        new = {}
        for old, freqs in need.items():
            for rest in rests:
                v = [cur.get((old, rest | t)) for t in local]
                if trick and len(freqs) >= 3:
                    d = [-1 if t == e else 1 for t in local]
                    dv = [None if v[i] is None else (d[i] * v[i][0], v[i][1]) for i in range(4)]
                    T = s.add(s.add(dv[0], dv[1]), s.add(dv[2], dv[3]))
                    for a in freqs:
                        sig = [chi(a, t) * d[i] for i, t in enumerate(local)]
                        sgn = 1 if sum(sig) > 0 else -1
                        odd = [i for i in range(4) if sig[i] != sgn]
                        assert len(odd) == 1
                        i = odd[0]
                        o = None if dv[i] is None else (-2 * dv[i][0], dv[i][1])
                        r = s.add(T, o)
                        if r is not None:
                            new[(old | a, rest)] = (sgn * r[0], r[1])
                else:
                    sub = {(0, t): v[i] for i, t in enumerate(local) if v[i] is not None}
                    res = pruned_r2(s, sub, (j, m + j), freqs)
                    for a in freqs:
                        if (a, 0) in res:
                            new[(old | a, rest)] = res[(a, 0)]
        cur = new
    s.outputs = [cur.get((nu, 0)) for nu in J]
    return s.prune()


def synthesis_r2(m, J, wts, bits):
    """inputs: c_nu (len J) then PX (N). out = PX + sum w_nu c_nu chi_nu."""
    N = 1 << (2 * m)
    s = SLP(len(J) + N)
    cur = {(nu, 0): (wts[i], i) for i, nu in enumerate(J)}   # (freq_left, x_done)
    left = N - 1
    for b in bits:
        new = {}
        for nu in sorted(set(k[0] & ~(1 << b) for k in cur)):
            for xd in sorted(set(k[1] for k in cur)):
                a = cur.get((nu, xd))
                c = cur.get((nu | (1 << b), xd))
                r0 = s.add(a, c)
                r1 = s.add(a, None if c is None else (-c[0], c[1]))
                if r0 is not None:
                    new[(nu, xd)] = r0
                if r1 is not None:
                    new[(nu, xd | (1 << b))] = r1
        cur = new
    s.outputs = [s.add((ONE, len(J) + x), cur.get((0, x))) for x in range(N)]
    return s.prune()


def synthesis_r4(m, J, wts, order, trick, add_px=True):
    N = 1 << (2 * m)
    s = SLP(len(J) + N)
    cur = {(nu, 0): (wts[i], i) for i, nu in enumerate(J)}
    for j in order:
        e = qbits(m, j)
        local = [0, 1 << j, 1 << (m + j), e]
        new = {}
        for nu in sorted(set(k[0] & ~e for k in cur)):
            for xd in sorted(set(k[1] for k in cur)):
                v = {a: cur[(nu | a, xd)] for a in local if (nu | a, xd) in cur}
                if not v:
                    continue
                if trick and len(v) >= 3:
                    # H4 = D (2Q-form) D: out(t) = +-(T - 2 u_a*) after twisting by d
                    d = {t: (-1 if t == e else 1) for t in local}
                    dv = {a: (d[a] * r[0], r[1]) for a, r in v.items()}
                    T = None
                    ks = sorted(dv)
                    if len(ks) == 4:
                        T = s.add(s.add(dv[ks[0]], dv[ks[1]]), s.add(dv[ks[2]], dv[ks[3]]))
                    else:
                        T = s.add(s.add(dv[ks[0]], dv[ks[1]]), dv[ks[2]])
                    for t in local:
                        sig = {a: chi(a, t) * d[a] for a in local}
                        sgn = 1 if sum(sig.values()) > 0 else -1
                        odd = [a for a in local if sig[a] != sgn]
                        assert len(odd) == 1
                        a = odd[0]
                        o = None if a not in dv else (-2 * dv[a][0], dv[a][1])
                        r = s.add(T, o)
                        if r is not None:
                            new[(nu, xd | t)] = (sgn * r[0], r[1])
                else:
                    stage = {(a, 0): r for a, r in v.items()}
                    for b in (j, m + j):
                        nx = {}
                        for f in sorted(set(k[0] & ~(1 << b) for k in stage)):
                            for y in sorted(set(k[1] for k in stage)):
                                a_ = stage.get((f, y))
                                c_ = stage.get((f | (1 << b), y))
                                r0 = s.add(a_, c_)
                                r1 = s.add(a_, None if c_ is None else (-c_[0], c_[1]))
                                if r0 is not None:
                                    nx[(f, y)] = r0
                                if r1 is not None:
                                    nx[(f, y | (1 << b))] = r1
                        stage = nx
                    for (f, t), r in stage.items():
                        new[(nu, xd | t)] = r
        cur = new
    s.outputs = [s.add((ONE, len(J) + x), cur.get((0, x))) if add_px else cur.get((0, x))
                 for x in range(N)]
    return s.prune()


def groups_of(m, J):
    """split J by the set S of axis pairs on which the frequency is (1,1)."""
    g = defaultdict(list)
    for nu in J:
        g[(nu & ((1 << m) - 1)) & (nu >> m)].append(nu)
    return sorted(g.items())


def analysis_grouped(m, J, rng, trick):
    """each group gets its own pair order, S pairs first."""
    N = 1 << (2 * m)
    s = SLP(N)
    ref = {}
    xr = [(ONE, x) for x in range(N)]
    for S, part in groups_of(m, J):
        order = sorted(range(m), key=lambda j: (-((S >> j) & 1), rng.random()))
        c = analysis_r4(m, part, tuple(order), trick)
        ref.update(zip(part, inline(s, c, xr)))
    s.outputs = [ref[nu] for nu in J]
    return s.prune()


def synthesis_grouped(m, J, wts, rng, trick, early):
    """inverse partial transform per group (S pairs last), then sum with PX."""
    N = 1 << (2 * m)
    k = len(J)
    s = SLP(k + N)
    pos = {nu: i for i, nu in enumerate(J)}
    acc = [(ONE, k + x) if early else None for x in range(N)]
    grp = groups_of(m, J)
    rng.shuffle(grp)
    for S, part in grp:
        order = sorted(range(m), key=lambda j: (((S >> j) & 1), rng.random()))
        c = synthesis_r4(m, part, [wts[pos[nu]] for nu in part], tuple(order), trick,
                         add_px=False)
        ins = [(ONE, pos[nu]) for nu in part] + [None] * N
        res = inline(s, c, ins)
        acc = [s.add(acc[x], res[x]) for x in range(N)]
    if not early:
        acc = [s.add((ONE, k + x), acc[x]) for x in range(N)]
    s.outputs = acc
    return s.prune()


def ranked(cands, rows, keep):
    """checked candidates: the best `keep` by G plus the best two by O."""
    cands = [c for c in cands if not getattr(c, "dictionary", False)]
    for c in cands:
        check_matrix(c.matrix(), rows)
    byg = sorted(cands, key=lambda c: c.G())
    byo = sorted(byg[:24] + cands[:4], key=lambda c: lower_O(c, trials=3)["ops"])
    out = []
    for c in byg[:keep] + byo[:2]:
        if all(c.gates != d.gates for d in out):
            out.append(c)
    return out


ANA = {}


def repair_pieces(m, J, wts, rng):
    """returns dict with analysis and synthesis candidate circuits [G-best, O-best]."""
    key = (m, tuple(J), tuple(wts))
    if key in ANA:
        return ANA[key]
    N = 1 << (2 * m)
    n = 2 * m
    arows = [{x: Fr(chi(nu, x)) for x in range(N)} for nu in J]
    # radix 2: rank all bit orders by the exact pruned gate count
    def r2count(bits):
        done, tot = 0, 0
        for k, b in enumerate(bits):
            done |= 1 << b
            tot += len(set(w & done for w in J)) * (1 << (n - k - 1))
        return tot
    orders = sorted(itertools.permutations(range(n)), key=r2count)
    cands = [analysis_r2(m, J, o) for o in orders[:6]]
    for o in itertools.permutations(range(m)):
        cands.append(analysis_r4(m, J, o, True))
        cands.append(analysis_r4(m, J, o, False))
    reps = 20 if N == 16 else 2
    for md in ("random", "depth", "lex"):
        for _ in range(reps if md != "lex" else 1):
            cands.append(greedy_circuit(N, arows, rng, md))
    for _ in range(12):
        for trick in (True, False):
            cands.append(analysis_grouped(m, J, rng, trick))
    sel = sorted(cands, key=lambda c: c.G())[:16]
    if N == 16:
        sel.append(dictionary(N, range(16)))
    cands.insert(0, pool_optimise(N, sel, arows, rng, budget=10.0 if N == 16 else 8.0,
                                  maxpool=MAXPOOL[N]))
    ana = ranked(cands, arows, 8)

    srows = []
    for x in range(N):
        r = {i: wts[i] * chi(nu, x) for i, nu in enumerate(J)}
        r[len(J) + x] = ONE
        srows.append(r)
    sc = []
    for o in itertools.islice(itertools.permutations(range(n)), 0, None, 1 if m == 2 else 24):
        sc.append(synthesis_r2(m, J, wts, o))
    for o in orders[:6]:
        sc.append(synthesis_r2(m, J, wts, tuple(reversed(o))))
        sc.append(synthesis_r2(m, J, wts, o))
    for o in itertools.permutations(range(m)):
        sc.append(synthesis_r4(m, J, wts, o, True))
        sc.append(synthesis_r4(m, J, wts, o, False))
    for md in ("random", "depth", "unit", "lex"):
        for _ in range(reps if md != "lex" else 1):
            sc.append(greedy_circuit(len(J) + N, srows, rng, md))
    for _ in range(8):
        for trick, early in itertools.product((True, False), (True, False)):
            sc.append(synthesis_grouped(m, J, wts, rng, trick, early))
    sel = sorted(sc, key=lambda c: c.G())[:16]
    if N == 16:
        sel.append(signed_combos(len(J) + N, len(J), wts))
    sc.insert(0, pool_optimise(len(J) + N, sel, srows, rng, budget=10.0 if N == 16 else 8.0,
                               maxpool=MAXPOOL[N]))
    syn = ranked(sc, srows, 8)
    ANA[key] = (ana, syn, arows, srows)
    return ANA[key]


# --------------------------------------------------------------------------
def finalize(s, want, label):
    """value-number, then check exactly in both forms; returns G circuit."""
    t = value_number(s)
    check_slp(t, want)
    return t


def O_counts(circs, want):
    """best explicit O program over circuits: strict and up to a global scale."""
    res = {}
    for free in (False, True):
        best = None
        for c in circs:
            o = lower_O(c, trials=60 if c.G() < 1500 else 6, free_scale=free)
            if best is None or o["ops"] < best["ops"]:
                best = o
        check_O(best, want)
        res[free] = best
    return res


def case_b1(m, u, v, rng, F):
    N = 1 << (2 * m)
    p, preds = choose_predictor(m, 0, u, v, rng, keep=(4, 2) if N == 16 else (3, 2))
    J, wts = [], []
    for nu in range(N):
        c = bin((nu & ((1 << m) - 1)) & (nu >> m)).count("1")
        z = (-1) ** c
        diff = z - peval(p, c)
        if u <= c <= v:
            assert diff == 0
        elif diff:
            J.append(nu)
            wts.append(diff / N)
    pieces = repair_pieces(m, J, wts, rng) if J else None
    norepair_fails = None
    pool = []                  # (gate count, circuit with extra signal outputs, parts)
    xr = [(ONE, x) for x in range(N)]
    for (ds, stages, lam), pick in itertools.product(preds, ("G", "O")):
        g0 = SLP(N)
        inter = []
        px = build_predictor(g0, xr, stages, lam, pick, rng, inter)
        npred = len(g0.gates)
        combos = itertools.product(pieces[0], pieces[1]) if J else [(None, None)]
        for ana, syn in combos:
            g = SLP(N)
            g.gates = list(g0.gates)
            g.memo = dict(g0.memo)
            if J:
                cf = inline(g, ana, xr)
                na = len(g.gates) - npred
                out = inline(g, syn, cf + px)
                ns = len(g.gates) - npred - na
            else:
                cf, out, na, ns = [], px, 0, 0
            g.outputs = out + inter + cf
            t = value_number(g)
            part = {"predictor": npred, "analysis": na, "synthesis_add": ns,
                    "total_after_dedup": t.G(), "deltas": [str(d) for d in ds]}
            pool.append((t.G(), len(pool), t, part))
        if J and norepair_fails is None:
            t = SLP(N)
            t.gates = g0.gates
            t.outputs = px
            norepair_fails = t.matrix() != F
            assert norepair_fails
    pool.sort(key=lambda e: e[:2])
    built, parts = [], []
    for _, _, t, part in pool[:6]:
        c = SLP(N)
        c.gates, c.outputs = t.gates, t.outputs[:N]
        check_slp(c.prune(), F)
        built.append(c.prune())
        parts.append(part)
    # global pass: same targets (outputs, every stage vector, every coefficient)
    top = [e[2] for e in pool[:5]]
    rows = top[0].matrix()
    same = [c for c in top if c.matrix() == rows]
    gopt = pool_optimise(N, same, rows, rng, budget=6.0 if N == 16 else 10.0,
                         maxpool=MAXPOOL[N])
    check_matrix(gopt.matrix(), rows)
    c = SLP(N)
    c.gates, c.outputs = gopt.gates, gopt.outputs[:N]
    check_slp(c, F)
    dead = c.G() - c.prune().G()   # construction signals not read by an output stay counted
    if dead:
        log("global pass keeps", dead, "gates needed only for construction signals")
    built.append(c)
    parts.append({"global_pass": True, "total_after_dedup": c.G(), "gates_only_for_signals": dead})
    gi = min(range(len(built)), key=lambda i: built[i].G())
    ocs = O_counts(built, F)
    # sensitivity: repair optimised as one map (X, PX) -> output, no coefficient signals
    merged_G = built[gi].G()
    if J:
        ana, syn = pieces[0][0], pieces[1][0]
        mrows = []
        for x in range(N):
            d = defaultdict(Fr)
            for i, nu in enumerate(J):
                for y in range(N):
                    d[y] += wts[i] * chi(nu, x) * chi(nu, y)
            d = {k: a for k, a in d.items() if a}
            d[N + x] = ONE
            mrows.append(d)
        comp = SLP(2 * N)
        cf = inline(comp, ana, [(ONE, x) for x in range(N)])
        comp.outputs = inline(comp, syn, cf + [(ONE, N + x) for x in range(N)])
        mc = [comp.prune()]
        reps = 20 if N == 16 else 2
        for md in ("random", "depth", "lex"):
            for _ in range(reps if md != "lex" else 1):
                mc.append(greedy_circuit(2 * N, mrows, rng, md))
        sel = sorted(mc, key=lambda c: c.G())[:12]
        merged = []
        mopt = pool_optimise(2 * N, sel, mrows, rng, budget=3.0 if N == 16 else 8.0)
        check_matrix(mopt.matrix(), mrows)
        for ds, stages, lam in preds[:2]:
            g = SLP(N)
            xr = [(ONE, x) for x in range(N)]
            px = build_predictor(g, xr, stages, lam, "G", rng)
            g.outputs = inline(g, mopt, xr + px)
            t = finalize(g, F, "b1m")
            merged.append(t)
        merged_G = min([merged_G] + [t.G() for t in merged])
    res = {"window": [u, v], "batch": "b1", "G": built[gi].G(), "O": ocs[False]["ops"],
           "exact": True, "O_upto_scale": ocs[True]["ops"],
           "O_mults": ocs[False]["mults"], "G_merged_repair": merged_G,
           "exceptional_frequencies": len(J), "stages": v - u,
           "parts_G": parts[gi]}
    if J:
        res["no_repair_control_fails"] = bool(norepair_fails)
    return res, built[gi]


# ---------------- b2: all shifts, rho = 2 field repair ---------------------
def wht_circuit(m, kind):
    """unnormalised WHT in the character basis chi_nu(x) = (-1)^{nu.x}."""
    N = 1 << (2 * m)
    J = list(range(N))
    if kind == "G":
        c = analysis_r4(m, J, tuple(range(m)), True)
    else:
        c = analysis_r2(m, J, tuple(range(2 * m)))
    check_matrix(c.matrix(), [{x: Fr(chi(nu, x)) for x in range(N)} for nu in J])
    return c


def mat_inv(M):
    n = len(M)
    A = [list(map(Fr, M[i])) + [Fr(int(i == j)) for j in range(n)] for i in range(n)]
    for c in range(n):
        piv = next((r for r in range(c, n) if A[r][c]), None)
        if piv is None:
            return None
        A[c], A[piv] = A[piv], A[c]
        inv = 1 / A[c][c]
        A[c] = [a * inv for a in A[c]]
        for r in range(n):
            if r != c and A[r][c]:
                f = A[r][c]
                A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return [row[n:] for row in A]


def best_small(n, rows, rng, reps=30):
    cs = []
    for md in ("random", "depth", "unit"):
        for _ in range(reps):
            cs.append(greedy_circuit(n, rows, rng, md))
    sel = sorted(cs, key=lambda c: c.G())[:10]
    p = pool_optimise(n, sel, rows, rng, budget=0.3)
    for c in [p] + cs:
        check_matrix(c.matrix(), rows)
    return min([p] + cs, key=lambda c: (c.G(), lower_O(c, trials=3)["ops"]))


def choose_H(m, J0, rng):
    """s x W matrix with H restricted to every translate of J0 invertible."""
    W = 1 << m
    s = len(J0)
    translates = [sorted(b ^ k for b in J0) for k in range(W)]

    def valid(H):
        return all(mat_inv([[H[r][b] for b in T] for r in range(s)]) is not None
                   for T in translates)

    cands = []
    for chars in itertools.combinations(range(W), s):
        cands.append([[chi(a, b) for b in range(W)] for a in chars])
    for _ in range(40000):
        dens = rng.choice([s / (s * W), 1.5 / W, 2.0 / W, 3.0 / W, 0.3, 0.5, 0.8])
        H = [[0] * W for _ in range(s)]
        if rng.random() < 0.5:
            # each column has exactly one or two nonzeros
            for b in range(W):
                for r in rng.sample(range(s), min(s, 1 if rng.random() < 0.8 else 2)):
                    H[r][b] = 1 if rng.random() < 0.85 else -1
        else:
            for r in range(s):
                for b in range(W):
                    if rng.random() < dens:
                        H[r][b] = rng.choice([1, 1, -1])
        cands.append(H)
    scored = []
    for H in cands:
        nz = sum(1 for r in H for a in r if a)
        scored.append((nz, rng.random(), H))
    scored.sort()
    best = None
    tried = 0
    for nz, _, H in scored:
        if best is not None and tried > 150:
            break
        if not valid(H):
            continue
        tried += 1
        rows = [{b: Fr(H[r][b]) for b in range(W) if H[r][b]} for r in range(s)]
        trows = [{r: Fr(H[r][b]) for r in range(s) if H[r][b]} for b in range(W)]
        c1 = greedy_circuit(W, rows, rng)
        c2 = greedy_circuit(s, trows, rng)
        cost = 2 * c1.G() + 2 * c2.G()
        if best is None or cost < best[0]:
            best = (cost, H, rows, trows)
    cost, H, rows, trows = best
    return H, best_small(W, rows, rng), best_small(s, trows, rng)


def case_b2(m, u, v, rng, F, nrand):
    N = 1 << (2 * m)
    W = 1 << m
    g_c = interpolant(u, v, 1)
    preds = {}
    for beta in range(W):
        preds[beta] = choose_predictor(m, beta, u, v, rng)
    J0 = [b for b in range(W) if peval(g_c, bin(b).count("1")) != (-1) ** bin(b).count("1")]
    s = len(J0)
    if s:
        H, hc, htc = choose_H(m, J0, rng)
    circuits = []
    breakdown = []
    ctrl = {}
    for kind in ("G", "O"):
        g = SLP(W * N)
        X = [[(ONE, beta * N + x) for x in range(N)] for beta in range(W)]
        marks = [0]

        def mark():
            marks.append(len(g.gates))
            return marks[-1] - marks[-2]

        def P_apply(beta, refs):
            ds, stages, lam = preds[beta][1][0 if kind == "G" else -1]
            if not stages:
                return [None if r is None else (lam * r[0], r[1]) for r in refs]
            Wr = None
            for st in stages:
                cands = stage_best(st, rng)
                c = cands[0] if kind == "G" else min(cands, key=lambda c: lower_O(c, trials=4)["ops"])
                ins = list(refs) if st.first else Wr + list(refs)
                Wr = inline(g, c, ins)
            return [None if r is None else (lam * r[0], r[1]) for r in Wr]

        PX = [P_apply(b, X[b]) for b in range(W)]
        br = {"predictor_PX": mark()}
        if s == 0:
            out = PX
        else:
            wht = wht_circuit(m, kind)
            cols = [inline(g, hc, [PX[b][x] for b in range(W)]) for x in range(N)]
            HPX = [[cols[x][r] for x in range(N)] for r in range(s)]
            cols = [inline(g, hc, [X[b][x] for b in range(W)]) for x in range(N)]
            HX = [[cols[x][r] for x in range(N)] for r in range(s)]
            br["checks_H"] = mark()
            fr = [inline(g, wht, row) for row in HPX]
            fh = [inline(g, wht, row) for row in HX]
            br["forward_conversions"] = mark()
            A = [[None] * N for _ in range(s)]
            zA = [[None] * N for _ in range(s)]
            tcache = {}
            for nu in range(N):
                k = (nu & (W - 1)) & (nu >> m)
                z = (-1) ** bin(k).count("1")
                if k not in tcache:
                    J, dvals = [], []
                    for beta in range(W):
                        c = bin(k ^ beta).count("1")
                        pv = (-1) ** parity(beta) * peval(g_c, c)
                        assert peval(preds[beta][0], c) == pv
                        if pv != z:
                            J.append(beta)
                            dvals.append(pv - z)
                    assert J == sorted(b ^ k for b in J0)
                    HJ = [[H[r][b] for b in J] for r in range(s)]
                    Hi = mat_inv(HJ)
                    M = [[sum(Hi[i][a] * Hi[i][b] / dvals[i] for i in range(s)) / N
                          for b in range(s)] for a in range(s)]
                    rows = []
                    for a in range(s):
                        d = {}
                        for b in range(s):
                            if M[a][b]:
                                d[b] = M[a][b]
                                d[s + b] = -z * M[a][b]
                        rows.append(d)
                    joint = best_small(2 * s, rows, rng, 8)
                    two = SLP(2 * s)
                    diff = [two.add((ONE, b), (Fr(-z), s + b)) for b in range(s)]
                    mc = best_small(s, [{b: M[a][b] for b in range(s) if M[a][b]}
                                        for a in range(s)], rng, 8)
                    two.outputs = inline(two, mc, diff)
                    two = two.prune()
                    check_matrix(two.matrix(), rows)
                    tcache[k] = (min([joint, two], key=lambda c: c.G()),
                                 min([joint, two], key=lambda c: lower_O(c, trials=4)["ops"]))
                tc = tcache[k][0 if kind == "G" else 1]
                a = inline(g, tc, [fr[r][nu] for r in range(s)] + [fh[r][nu] for r in range(s)])
                for r in range(s):
                    A[r][nu] = a[r]
                    zA[r][nu] = None if a[r] is None else (z * a[r][0], a[r][1])
            br["tables"] = mark()
            Zr = [inline(g, wht, A[r]) for r in range(s)]
            FZr = [inline(g, wht, zA[r]) for r in range(s)]
            br["inverse_conversions"] = mark()
            cols = [inline(g, htc, [Zr[r][x] for r in range(s)]) for x in range(N)]
            Z = [[cols[x][b] for x in range(N)] for b in range(W)]
            cols = [inline(g, htc, [FZr[r][x] for r in range(s)]) for x in range(N)]
            FZ = [[cols[x][b] for x in range(N)] for b in range(W)]
            br["lift_Ht"] = mark()
            PZ = [P_apply(b, Z[b]) for b in range(W)]
            br["predictor_PZ"] = mark()

            def neg(r):
                return None if r is None else (-r[0], r[1])
            out = [[g.add(g.add(PX[b][x], neg(PZ[b][x])), FZ[b][x]) for x in range(N)]
                   for b in range(W)]
            br["output_adds"] = mark()
        g.outputs = [out[b][x] for b in range(W) for x in range(N)]
        want = [{b * N + k: a for k, a in F[x].items()} for b in range(W) for x in range(N)]
        t = finalize(g, want, "b2")          # exact on all W*N basis vectors
        # random rational batches
        forms = None
        for trial in range(nrand if kind == "G" else 2):
            xs = [Fr(rng.randrange(-999, 1000), rng.randrange(1, 60)) for _ in range(W * N)]
            vals = list(xs)
            for a, uu, bb, vv in t.gates:
                vals.append(a * vals[uu] + bb * vals[vv])
            for i, o in enumerate(t.outputs):
                b, x = divmod(i, N)
                target = sum(c * xs[b * N + k] for k, c in F[x].items())
                assert (0 if o is None else o[0] * vals[o[1]]) == target
        circuits.append(t)
        br["total_after_dedup"] = t.G()
        breakdown.append(br)
        if s and kind == "G":
            # negative controls: prediction alone must differ; skipping the division must differ
            tmp = SLP(W * N)
            tmp.gates = g.gates
            tmp.outputs = [PX[b][x] for b in range(W) for x in range(N)]
            xs = [Fr(rng.randrange(-999, 1000)) for _ in range(W * N)]
            vals = list(xs)
            for a, uu, bb, vv in g.gates:
                vals.append(a * vals[uu] + bb * vals[vv])
            tv = [sum(c * xs[b * N + k] for k, c in F[x].items()) for b in range(W) for x in range(N)]
            ctrl["no_repair_control_fails"] = any(
                (0 if o is None else o[0] * vals[o[1]]) != tv[i] for i, o in enumerate(tmp.outputs))
            ctrl["skip_division_control_fails"] = skip_division_fails(
                m, g_c, preds, J0, H, rng, F)
            assert all(ctrl.values())
    want = [{b * N + k: a for k, a in F[x].items()} for b in range(W) for x in range(N)]
    gi = min(range(len(circuits)), key=lambda i: circuits[i].G())
    ocs = O_counts(circuits, want)
    tot = circuits[gi].G()

    def per(t):
        return -(-t // W)
    res = {"window": [u, v], "batch": "b2", "G": per(tot), "O": per(ocs[False]["ops"]),
           "exact": True, "O_upto_scale": per(ocs[True]["ops"]),
           "G_all_blocks": tot, "O_all_blocks": ocs[False]["ops"], "blocks": W,
           "G_per_block_exact": str(Fr(tot, W)),
           "O_per_block_exact": str(Fr(ocs[False]["ops"], W)),
           "repair_rows_s": s, "stages": v - u,
           "parts_G_all_blocks": breakdown[gi]}
    if s:
        res["H"] = H
        res.update(ctrl)
    return res, circuits[gi]


def skip_division_fails(m, g_c, preds, J0, H, rng, F):
    """matrix-level control at the spectral level: with D = identity the repair is wrong."""
    W = 1 << m
    s = len(J0)
    for k in range(W):
        z = (-1) ** bin(k).count("1")
        J = sorted(b ^ k for b in J0)
        pv = [(-1) ** parity(b) * peval(g_c, bin(k ^ b).count("1")) for b in range(W)]
        X = [Fr(rng.randrange(1, 1000)) for _ in range(W)]
        Hi = mat_inv([[H[r][b] for b in J] for r in range(s)])
        He = [sum(H[r][b] * (pv[b] - z) * X[b] for b in range(W)) for r in range(s)]
        eJ = [sum(Hi[i][r] * He[r] for r in range(s)) for i in range(s)]
        for divide in (True, False):
            XJ = [eJ[i] / (pv[J[i]] - z) if divide else eJ[i] for i in range(s)]
            a = [sum(Hi[i][r] * XJ[i] for i in range(s)) for r in range(s)]
            Z = [sum(H[r][b] * a[r] for r in range(s)) for b in range(W)]
            out = [pv[b] * X[b] - pv[b] * Z[b] + z * Z[b] for b in range(W)]
            ok = all(out[b] == z * X[b] for b in range(W))
            if divide:
                assert ok
            elif not ok:
                return True
    return False


# --------------------------------------------------------------------------
def calibrate(m, rng):
    N = 1 << (2 * m)
    out = {}
    H = [{t: Fr(chi(s, t)) for t in range(N)} for s in range(N)]
    cs = []
    modes = {"lex": 1, "depth": 12 if N == 16 else 3, "random": 40 if N == 16 else 4,
             "unitdepth": 4 if N == 16 else 1}
    per_mode = {}
    for md, r in modes.items():
        for _ in range(r):
            c = greedy_circuit(N, H, rng, md)
            check_matrix(c.matrix(), H)
            cs.append(c)
            per_mode[md] = min(per_mode.get(md, 10 ** 9), c.G())
    g = min(cs, key=lambda c: c.G())
    pool = pool_optimise(N, sorted(cs, key=lambda c: c.G())[:10], H, rng,
                         budget=5.0 if N == 16 else 15.0)
    check_matrix(pool.matrix(), H)
    ocs = O_counts([g, pool], H)
    out["greedy_G_by_mode"] = per_mode
    out["greedy_G"] = g.G()
    out["greedy_plus_pool_G"] = min(g.G(), pool.G())
    out["greedy_plus_pool_O"] = ocs[False]["ops"]
    # explicit reference circuits
    r2 = analysis_r2(m, list(range(N)), tuple(range(2 * m)))
    r4 = analysis_r4(m, list(range(N)), tuple(range(m)), True)
    for c in (r2, r4):
        check_matrix(c.matrix(), H)
    out["butterfly_explicit_G"] = r2.G()
    out["butterfly_explicit_O"] = lower_O(r2)["ops"]
    out["radix4_7gate_explicit_G"] = r4.G()
    out["radix4_7gate_explicit_O"] = lower_O(r4)["ops"]
    # pool optimiser given the structured signals as well
    both = pool_optimise(N, [g, r4, r2], H, rng, budget=5.0)
    out["pool_with_structured_candidates_G"] = both.G()
    out["butterfly_reference"] = {16: 64, 64: 384}[N]
    return out


def merge():
    parts = [json.load(open(os.path.join(HERE, "codelet_%d.json" % n))) for n in (16, 64)]
    out = {"meta": parts[0]["meta"], "calibration": {}, "monomial_map": {}}
    out["meta"]["cpu_seconds"] = {n: p["meta"].get("cpu_seconds") for n, p in zip((16, 64), parts)}
    for n, p in zip(("16", "64"), parts):
        out["calibration"][n] = p["calibration"][n]
        out["monomial_map"][n] = p["monomial_map"][n]
        out[n] = p[n]
    base = {"16": {"G_sussman": 52, "G_butterfly": 64, "O": 64},
            "64": {"G_sussman": 304, "G_butterfly": 384, "O": 384}}
    out["baselines"] = base
    out["verdict"] = {}
    for n in ("16", "64"):
        g = min(out[n], key=lambda c: c["G"])
        o = min(out[n], key=lambda c: c["O"])
        of = min(out[n], key=lambda c: c["O_upto_scale"])
        pick = lambda c, k: {"count": c[k], "window": c["window"], "batch": c["batch"]}
        killed = g["G"] >= base[n]["G_sussman"] and of["O_upto_scale"] >= base[n]["O"]
        out["verdict"][n] = {"best_G": pick(g, "G"), "best_O": pick(o, "O"),
                             "best_O_upto_scale": pick(of, "O_upto_scale"),
                             "result": "kill" if killed else "below baseline"}
    with open(os.path.join(HERE, "codelet.json"), "w") as f:
        json.dump(out, f, indent=1)
    print(json.dumps(out["verdict"], indent=1))


def main():
    if sys.argv[1:] == ["merge"]:
        return merge()
    rng = random.Random(SEED)
    resume = "resume" in sys.argv[1:]      # keep cases already saved for this N
    only_n = [int(a) for a in sys.argv[1:] if a != "resume"] or [16, 64]
    result = {"meta": {"seed": SEED, "python": sys.version.split()[0],
                       "note": "G: two-input gates; O: adds, subs and non +-1 constant multiplies. "
                               "b2 G and O are per block, rounded up."}}
    result["calibration"] = {}
    for N in only_n:
        m = {16: 2, 64: 3}[N]
        F = F_matrix(m)
        result.setdefault("monomial_map", {})[str(N)] = monomial_map(m)
        log("N", N, result["monomial_map"][str(N)])
        old = {}
        if resume and len(only_n) == 1:
            old = json.load(open(os.path.join(HERE, "codelet_%d.json" % N)))
            LOG[:0] = open(os.path.join(HERE, "run_%d.log" % N)).read().splitlines()
        result["calibration"][str(N)] = (old.get("calibration", {}).get(str(N))
                                         or calibrate(m, rng))
        log("calibration", N, result["calibration"][str(N)])
        result[str(N)] = list(old.get(str(N), []))
        have = {(c["batch"], tuple(c["window"])) for c in result[str(N)]}
        for batch in ("b1", "b2"):
            for u in range(m + 1):
                for v in range(u, m + 1):
                    if (batch, (u, v)) in have:
                        continue
                    if batch == "b1":
                        res, circ = case_b1(m, u, v, rng, F)
                    else:
                        res, circ = case_b2(m, u, v, rng, F, 20 if N == 16 else 3)
                    result[str(N)].append(res)
                    log(N, batch, [u, v], "G", res["G"], "O", res["O"], "O_free",
                        res["O_upto_scale"], "merged", res.get("G_merged_repair", "-"),
                        res.get("parts_G", res.get("parts_G_all_blocks")))
                    save(result, only_n)
    log("done; cpu seconds", round(time.process_time(), 1))
    result["meta"]["cpu_seconds"] = round(time.process_time(), 1)
    save(result, only_n)


def save(result, only_n):
    tag = "" if len(only_n) == 2 else "_%d" % only_n[0]
    with open(os.path.join(HERE, "codelet%s.json" % tag), "w") as f:
        json.dump(result, f, indent=1)
    with open(os.path.join(HERE, "run%s.log" % tag), "w") as f:
        f.write("\n".join(LOG) + "\n")


if __name__ == "__main__":
    main()
