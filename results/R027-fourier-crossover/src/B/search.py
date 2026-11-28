"""Global least-k searches (modes i and ii)."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from core import *

def b_at(m, r):
    B = ceil_sqrt(2 * m * r)
    D = 2 * B + 1
    b = 2
    while b < D:
        b *= 2
    return b

def intervals(mmax):
    """Yield (r, b, lo, hi): maximal runs of odd m in [3, mmax] with constant r and b."""
    r = 3
    while True:
        lo = max(3, (1 << (r - 2)) + 1)
        hi = (1 << (r - 1)) - 1
        if lo > mmax:
            return
        hi = min(hi, mmax if mmax % 2 else mmax - 1)
        if lo % 2 == 0:
            lo += 1
        cur = lo
        while cur <= hi:
            b = b_at(cur, r)
            beta = b.bit_length() - 1
            # largest m with b(m) <= 2^beta: 2mr <= (2^(beta-1)-1)^2
            top = ((1 << (beta - 1)) - 1) ** 2 // (2 * r)
            top = min(top, hi)
            if top % 2 == 0:
                top -= 1
            assert top >= cur and b_at(top, r) == b
            yield r, b, cur, top
            cur = top + 2
        r += 1

def win_ii(m, L, e, b, j, tail):
    """2^j * calls < A, exact integers. tail in {'bound','zero'}."""
    D = L * ((1 << e) - 2) + 2
    A = 2 * (m + D - 1)
    t = L // 2
    E = e * (L - t)
    main = 4 * b * D * (((1 + e) ** L << E) + m)      # = calls_main * 2^E
    if tail == 'zero':
        return (main << j) < (A << E)
    m3 = m ** 3
    return ((main * m3 + ((2 * A) << E)) << j) < ((A * m3) << E)

def win_i_int(m, b, j):
    # 2^j * 4b < 2m ; tail cannot change it (NOTES.md)
    return (4 * b << j) < 2 * m

JWIN = 140

def mode_i(mmax=10**6):
    best = None
    first = None
    for m in range(3, mmax + 1, 2):
        b = b_at(m, r_of(m))
        if not win_i_int(m, b, 0):
            continue
        if first is None:
            first = m
        j = 0
        while j + 1 <= m and win_i_int(m, b, j + 1):
            j += 1
        k = 3 * m - j
        if best is None or k < best[0]:
            best = (k, m, j)
    return best, first

def mode_ii(tail='bound', mmax=1 << 400, Lmax=64, emax=256, verbose=False):
    ivs = list(intervals(mmax))
    best = None       # (k, m, L, e, j)
    best_alt = None   # alternative W = 2^m q^L
    per = {}
    for e in range(1, emax + 1):
        for L in range(2, Lmax + 1):
            D = L * ((1 << e) - 2) + 2
            base = 2 * D - 2 - 410
            def pruned(m):
                lb = 3 * m + base
                a = best is not None and lb >= best[0]
                c = best_alt is not None and lb + L * e >= best_alt[0]
                return a and c
            if pruned(3):
                continue
            m0 = None
            for (r, b, lo, hi) in ivs:
                if pruned(lo):
                    break
                if lo <= 10**5 and tail == 'bound':
                    tl = 'zero'   # necessary condition for m <= 1e5; see check below
                else:
                    tl = tail
                if not win_ii(hi, L, e, b, 0, tl):
                    continue
                # binary search least odd m in [lo, hi]
                a_, z_ = lo, hi
                while a_ < z_:
                    mid = (a_ + z_) // 2
                    if mid % 2 == 0:
                        mid -= 1
                    if mid < a_:
                        mid = a_
                    if win_ii(mid, L, e, b, 0, tl):
                        z_ = mid
                    else:
                        a_ = mid + 2
                m0 = a_
                if m0 <= 10**5:
                    raise RuntimeError(f'mode ii win at m<=1e5: {m0} {L} {e}')
                break
            if m0 is None:
                continue
            # j window
            cands = []
            for m in range(m0, m0 + 2 * JWIN, 2):
                if m > mmax:
                    break
                b = b_at(m, r_of(m))
                if not win_ii(m, L, e, b, 0, tail):
                    continue
                j = 0
                while j + 1 <= m and win_ii(m, L, e, b, j + 1, tail):
                    j += 1
                k = 3 * m + 2 * D - 2 - j
                cands.append((k, m, L, e, j))
                ka = k + L * e
                if best_alt is None or (ka, m, L, e) < best_alt[:4]:
                    best_alt = (ka, m, L, e, j)
            kbest = min(cands)
            per[(L, e)] = (m0, kbest)
            if best is None or kbest < best:
                best = kbest
            if verbose:
                print(L, e, m0.bit_length(), kbest[0].bit_length(), flush=True)
    return best, best_alt, per

if __name__ == '__main__':
    import time
    t0 = time.time()
    print(mode_i(), time.time() - t0)
    t0 = time.time()
    bst, alt, per = mode_ii(verbose=True)
    print(bst, alt, time.time() - t0)
