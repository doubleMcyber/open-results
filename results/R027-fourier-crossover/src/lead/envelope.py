# Lead figure data (v2 conventions). Float version of the agreed formulas; exactness is checked against the
# calculators' 20 sets in verify_sets(). Output: envelope_i.csv, envelope_ii.csv with columns log2N, ratio, m, L, e.
import sys, math, json
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from check import window, tail
from fractions import Fraction as Fr

def stages_and_conv(m, A):
    r, mu, B, u, v, Dp, b = window(m)
    s0 = (u <= 0 and v >= m)
    if s0: return b, 0.0, b
    t = float(tail(m, u, v)) if m <= 3000 else 1.0/(2*float(m)**3)  # conversion term is below 1e-9 calls here
    return 4*b, 4*t*A, b

def mode_i(m):
    A = 2*m; st, conv, b = stages_and_conv(m, A)
    return 2*st + conv, A

def stage_info(m):
    r, mu, B, u, v, Dp, b = window(m)
    if u <= 0 and v >= m: return b, 0.0
    t = float(tail(m, u, v)) if m <= 3000 else 1.0/(2*float(m)**3)
    return 4*b, 4*t

def best_ii(m):
    st, ct = stage_info(m)
    lm = math.log2(m); best = None
    for L in range(2, 41):
        t = L//2
        for e in range(1, 121):
            q = 2.0**e; D = L*(q-2)+2; A = 2*(m+D-1)
            c = st*D*((1+e)**L + 2.0**(lm - e*(L-t))) + ct*A
            k = A + m; val = (c + m)/k
            if best is None or val < best[0]: best = (val, k, L, e)
    return best

def mode_ii(m, L, e):
    st, ct = stage_info(m); q = 2**e; D = L*(q-2)+2; t = L//2; A = 2*(m+D-1)
    return st*D*((1+e)**L + float(Fr(m, q**(L-t)))) + ct*A, A

if __name__ == '__main__':
    out = open('envelope_i.csv', 'w'); out.write('log2N,ratio,m\n')
    m = 3
    while m < 40000:
        c, A = mode_i(m); out.write(f'{A+m},{(c+m)/(A+m):.8g},{m}\n')
        m = m + 2 if m < 200 else int(m*1.02) | 1
    out.close()
    out = open('envelope_ii.csv', 'w'); out.write('log2N,ratio,m,L,e\n')
    x = 1.6
    while x < 146:
        m = int(2**x) | 1
        v, k, L, e = best_ii(m)
        out.write(f'{k},{v:.8g},{m},{L},{e}\n'); x += 0.25
    out.close()
