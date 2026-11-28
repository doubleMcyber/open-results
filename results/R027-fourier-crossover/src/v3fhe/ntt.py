"""R5: NTTs over Goldilocks and BabyBear. Executed counted transforms and counts per size.

Cost unit: multiplications of a variable by a field scalar that is not +-2^s (a shift; for Goldilocks
2^s with s a multiple of 3 covers the 64th roots, but every power of two is a shift and is listed as one).
Multiplications of two variables are also counted as multiplications.  Additions/subtractions and
shifts are listed separately.  Run: python3 -I ntt.py  (writes ntt.json).
"""
import json, math, random

GL = 2 ** 64 - 2 ** 32 + 1
BB = 15 * 2 ** 27 + 1

class Ctr:
    def __init__(s, p):
        s.p = p; s.mul = 0; s.add = 0; s.shift = 0
        o = p - 1
        for q in (2, 3, 5, 17, 257, 65537):
            while o % q == 0 and pow(2, o // q, p) == 1: o //= q
        s.ord2 = o; s.pow2 = {}
        for t in range(min(o, 192 if p == GL else 32)):
            s.pow2[pow(2, t, p)] = t; s.pow2[pow(2, o - t, p)] = -t          # 2^t and 2^-t
    def smul(s, c, x):
        c %= s.p
        if c == 1: return x
        if c == s.p - 1: s.add += 1; return (-x) % s.p          # negation as a subtraction
        if c in s.pow2 or (s.p - c) in s.pow2: s.shift += 1; return c * x % s.p
        s.mul += 1; return c * x % s.p
    def vmul(s, x, y): s.mul += 1; return x * y % s.p
    def a(s, x, y): s.add += 1; return (x + y) % s.p
    def sub(s, x, y): s.add += 1; return (x - y) % s.p

def root(p, n):
    assert (p - 1) % n == 0
    for g in range(2, 200):
        w = pow(g, (p - 1) // n, p)
        if all(pow(w, n // q, p) != 1 for q in {2, 3, 5, 7, 17, 257, 65537} if n % q == 0): return w
    raise ValueError

def naive(x, w, p):
    n = len(x); return [sum(x[j] * pow(w, i * j, p) for j in range(n)) % p for i in range(n)]

def bitrev(x):
    n = len(x); b = n.bit_length() - 1
    return [x[int(format(i, f'0{b}b')[::-1], 2)] for i in range(n)]

def dit_radix2(C, x, w, plonky3=False):
    """Iterative radix-2 DIT (Plonky3 Radix2Dit structure: layer, blocks, twiddle-free first butterfly).
    plonky3=True multiplies by every twiddle except 1 as a generic field multiplication."""
    p = C.p; n = len(x); a = bitrev(x); h = 1
    while h < n:
        wl = pow(w, n // (2 * h), p)
        for s in range(0, n, 2 * h):
            t = 1
            for j in range(h):
                u, v = a[s + j], a[s + j + h]
                if j == 0: tv = v
                elif plonky3: tv = C.vmul(t, v)
                else: tv = C.smul(t, v)
                a[s + j], a[s + j + h] = C.a(u, tv), C.sub(u, tv)
                t = t * wl % p
        h *= 2
    return a

def four_step(C, x, w, radix):
    """Cooley-Tukey with blocks of size `radix` (each block by radix-2 with shift-aware scalars),
    twiddles between block stages.  n must be a power of radix."""
    p = C.p; n = len(x)
    if n == radix: return dit_radix2(C, x, w)
    n2 = radix; n1 = n // n2
    cols = [four_step(C, x[j2::n2], pow(w, n2, p), radix) for j2 in range(n2)]   # n2 sub-DFTs of length n1
    out = [0] * n
    for k1 in range(n1):
        row = [C.smul(pow(w, j2 * k1, p), cols[j2][k1]) for j2 in range(n2)]
        res = dit_radix2(C, row, pow(w, n1, p))
        for k2 in range(n2): out[k1 + n1 * k2] = res[k2]
    return out

def newton_cyclic(C, x, w, toeplitz_ntt):
    """Part 3 route for one cyclic axis (layers.tex 114-151): V = diag(H) T diag(c) T^T diag(H), q = w,
    T lower triangular Toeplitz with entries 1/H_k.  Each Toeplitz is applied through a cyclic
    convolution of length 2n computed with three... here two transforms (the kernel transform is fixed,
    precomputed) plus 2n pointwise products, all counted."""
    p = C.p; n = len(x); q = w
    H = [1] * n
    for i in range(1, n): H[i] = H[i - 1] * (1 - pow(q, i, p)) % p
    inv = lambda y: pow(y, p - 2, p)
    t = [inv(h) for h in H]
    c = [pow(-1, j, p) * pow(q, j * (j - 1) // 2, p) * inv(H[j]) % p for j in range(n)]
    b = 2 * n; wb = root(p, b); kern = [t[k] if k < n else 0 for k in range(b)]
    kh = naive(kern, wb, p)                                        # fixed operand: precomputed, uncounted
    binv = inv(b)
    def toep_lower(v):                                             # y_i = sum_{j<=i} t_{i-j} v_j
        vv = list(v) + [0] * n
        vh = toeplitz_ntt(C, vv, wb)
        prod = [C.smul(kh[i] * binv % p, vh[i]) for i in range(b)]   # 1/b folded into the fixed operand
        y = toeplitz_ntt(C, prod, inv(wb))
        return y[:n]
    def toep_upper(v):                                             # T^T v, by reversal
        return toep_lower(v[::-1])[::-1]
    y = [C.smul(H[i], x[i]) for i in range(n)]
    y = toep_upper(y)
    y = [C.smul(c[i], y[i]) for i in range(n)]
    y = toep_lower(y)
    y = [C.smul(H[i], y[i]) for i in range(n)]
    diag_nontrivial = sum(1 for arr in (H, c, H) for v in arr if v % p not in C.pow2 and (p - v) % p not in C.pow2)
    return y, diag_nontrivial

def run_checks():
    random.seed(5); res = {}
    for name, p in (('goldilocks', GL), ('babybear', BB)):
        C0 = Ctr(p); r = {'ord_of_2': C0.ord2, 'two_power_part_of_ord2': C0.ord2 & -C0.ord2}
        n = 4096; w = root(p, n); x = [random.randrange(p) for _ in range(n)]
        idx = random.sample(range(n), 64)
        ref = {i: sum(x[j] * pow(w, i * j, p) for j in range(n)) % p for i in idx}
        C = Ctr(p); y = dit_radix2(C, x, w, plonky3=True); assert all(y[i] == ref[i] for i in idx)
        r['plonky3_radix2_4096'] = dict(mul=C.mul, add=C.add, shift=C.shift,
                                        formula_mul=(n // 2) * 12 - (n - 1), formula_PREREG=(n // 2) * 12)
        assert C.mul == (n // 2) * 12 - (n - 1)
        C = Ctr(p); y = dit_radix2(C, x, w); assert all(y[i] == ref[i] for i in idx)
        r['radix2_shiftaware_4096'] = dict(mul=C.mul, add=C.add, shift=C.shift)
        C = Ctr(p); y = four_step(C, x, w, 64); assert all(y[i] == ref[i] for i in idx)
        r['radix64_4096'] = dict(mul=C.mul, add=C.add, shift=C.shift, ingonyama_formula=round(21 / 64 * (n // 2) * 12))
        # full exact check at 1024 of the Part 3 Newton route
        m = 1024; wm = root(p, m); xm = [random.randrange(p) for _ in range(m)]; refm = naive(xm, wm, p)
        C = Ctr(p); ym, dn = newton_cyclic(C, xm, wm, lambda C_, v, ww: dit_radix2(C_, v, ww)); assert ym == refm
        Cb = Ctr(p); yb = dit_radix2(Cb, xm, wm); assert yb == refm
        r['newton_part3_1024_exact'] = dict(mul=C.mul, add=C.add, shift=C.shift, diag_nontrivial=dn,
                                           mul_per_entry=C.mul / m, baseline_radix2_mul_per_entry=Cb.mul / m)
        res[name] = r
        print(name, json.dumps(r))
    return res

def counts():
    out = {}
    for k in range(20, 31):
        N = 2 ** k
        r2 = k / 2; p3 = k / 2 - 1 + 1 / N
        r64_ing = 21 / 64 * k / 2
        # executed-structure radix-64 (mixed radix 2^(k mod 6) block, then 64-blocks): twiddle layers between stages
        stages = math.ceil(k / 6); r64_exec = (stages - 1) * 1.0       # at most one twiddle mult per entry per layer
        part3_lb = 3 + 2 * 8                                           # 3 Newton diagonals + 2 Toeplitz x erN>=8n pointwise
        out[k] = dict(N=N,
            goldilocks=dict(radix2_PREREG=r2, plonky3_radix2_dit=round(p3, 6), radix64_ingonyama=round(r64_ing, 4),
                            radix64_executed_structure_upper=r64_exec, construction_part3_lower_bound=part3_lb,
                            construction_best_hybrid=r64_exec, adds_radix2=k),
            babybear=dict(in_base_field=k <= 27, radix2_PREREG=r2, plonky3_radix2_dit=round(p3, 6),
                          construction_part3_lower_bound=part3_lb),
            construction_fewer_than_best_baseline=False)
    return out

if __name__ == '__main__':
    chk = run_checks(); cnt = counts()
    json.dump(dict(model=__doc__.strip(), checks=chk, per_entry_mults_by_log2N=cnt), open('ntt.json', 'w'), indent=1)
    for k, v in cnt.items(): print(k, v['goldilocks'])
