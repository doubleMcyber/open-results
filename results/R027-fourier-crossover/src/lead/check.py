# Lead-side spot check (not shared with workers). l = 2.
from fractions import Fraction as Fr
from math import comb, isqrt
import sys

def ceil_sqrt(n):
    s = isqrt(n); return s if s*s == n else s+1

def window(m):
    r = 0
    while 2**r < 2*m: r += 1
    B = ceil_sqrt(2*m*r)              # (l-1)*ceil(sqrt(2 m r))
    mu = Fr(m, 2)
    u = (mu - B).__floor__(); v = (mu + B).__ceil__()
    Dp = v - u
    b = 2
    while b < max(2, Dp): b *= 2
    return r, mu, B, u, v, Dp, b

def tail(m, u, v):
    if m > 100000: return Fr(1, 2*m**3)
    inside = sum(comb(m, c) for c in range(max(u,0), min(v,m)+1))
    return Fr(2**m - inside, 2**m)

def rank_gamma(L, q):
    # Gamma(v,w) = 1 + Delta mod 2 = (1+L) + #matches mod 2. Vectors x_v=(1, e_{v_1},...,e_{v_L}), form diag(1+L, I).
    # rank Gamma = rank of the form restricted to U = span{x_v}. Basis of U: x_0 and e_{p,0}+e_{p,a}, a=1..q-1.
    n = 1 + L*q
    basis = []
    x0 = [0]*n; x0[0] = 1
    for p in range(L): x0[1+p*q] = 1
    basis.append(x0)
    for p in range(L):
        for a in range(1, q):
            w = [0]*n; w[1+p*q] = 1; w[1+p*q+a] = 1; basis.append(w)
    g0 = (1+L) % 2
    def form(x, y): return (g0*x[0]*y[0] + sum(x[i]*y[i] for i in range(1, n))) % 2
    G = [[form(x, y) for y in basis] for x in basis]
    # rank over F2
    rows = [int(''.join(map(str, r)), 2) for r in G]; rk = 0
    nb = len(G)
    for bit in reversed(range(nb)):
        piv = next((i for i in range(rk, nb) if rows[i] >> bit & 1), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for i in range(nb):
            if i != rk and rows[i] >> bit & 1: rows[i] ^= rows[rk]
        rk += 1
    return rk

def brute_rank(L, q):
    import itertools
    labels = list(itertools.product(range(q), repeat=L))
    rows = []
    for v in labels:
        bits = 0
        for w in labels:
            d = sum(a != c for a, c in zip(v, w))
            bits = bits*2 + ((1 + d) % 2)
        rows.append(bits)
    rk = 0; nb = len(labels)
    for bit in reversed(range(nb)):
        piv = next((i for i in range(rk, nb) if rows[i] >> bit & 1), None)
        if piv is None: continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for i in range(nb):
            if i != rk and rows[i] >> bit & 1: rows[i] ^= rows[rk]
        rk += 1
    return rk

if __name__ == '__main__':
    for L, q in [(2,2),(2,4),(3,2),(3,4),(4,2),(2,8),(5,2)]:
        print('rank', L, q, rank_gamma(L, q), brute_rank(L, q))
    # mode (i) least winning m
    for m in range(3, 2000, 2):
        r, mu, B, u, v, Dp, b = window(m)
        A = 2*m
        calls = 4*b + 4*tail(m, u, v)*A
        if calls < A:
            print('mode i least m', m, 'b', b, 'Dp', Dp, 'calls', float(calls), 'A', A, 'k', A + m); break
