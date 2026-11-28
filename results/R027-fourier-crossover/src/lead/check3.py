import sys; sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from check import window, rank_gamma
from fractions import Fraction as Fr
bad = [(L, q) for L in range(2, 13) for q in (2, 4, 8, 16, 32, 64) if rank_gamma(L, q) != L*(q-2)+2]
print('rank formula exceptions (L<=12, q<=64):', bad)
def Drank(L, q): return L*(q-2)+2
def calls_ii(m, L, q):
    r, mu, B, u, v, Dp, b = window(m)
    D = Drank(L, q); t = L//2
    stage = D*((1+q.bit_length()-1)**L + Fr(m, q**(L-t)))
    A = 2*(m+D-1)
    return 4*b*stage + 4*Fr(1, 2*m**3)*A, A, b
# for each (L,e) find least odd m with a win, scanning m over powers-of-two intervals of b (b constant on stretches)
best = None
for L in range(2, 41):
    t = L//2
    for e in range(1, 120):
        q = 2**e
        # coarse scan over m = 2^x + 1
        for x in range(2, 400):
            m = 2**x + 1
            c, A, b = calls_ii(m, L, q)
            if c < A:
                k = A + m
                if best is None or k < best[0]: best = (k, m, L, q, x)
                break
print('coarse best (m = 2^x+1 grid):', best[1:], 'log2 k ~', best[0].bit_length())
