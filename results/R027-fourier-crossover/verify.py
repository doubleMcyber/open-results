"""Cheap checks for R027. Standard library only.

    python3 -I verify.py              prints PASS/FAIL per check and writes results/verify.txt (about 40 s)

What it does:
  1. Compares calculators A and B on the published result files (round 2: 0 mismatches expected;
     round 1: only the log2 log2 W_paper column differs, as recorded) and the viability-lane
     calculators v3A and v3B on all 24 variants and both budget tables.
  2. Recomputes from its own code, without importing either calculator:
     the mode (i) crossover (least winning m is 2049, k = 6147), the mode (ii) argmin and its margins,
     the D_rank closed form on small cases, the lean-variant crossovers k = 38 (butterfly) and
     k = 82 (Sussman), the projector stage of 7 gates per 4 entries, and the codelet and predictor
     kill arithmetic.
  3. Recomputes the digit count of 2^6147 and the atom comparison.
  4. Reruns the m = 3 exact toy (src/toy/check.py).
Slower reruns of the calculators themselves are listed in results/RERUN.md.
"""
import json
import math
import os
import subprocess
import sys
from fractions import Fraction as Fr
from math import comb, isqrt, log10, log2, pi

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, 'data')
lines, failed = [], []


def say(text=''):
    lines.append(text)
    print(text)


def check(name, ok, detail=''):
    say('%-4s %s%s' % ('PASS' if ok else 'FAIL', name, ': ' + detail if detail else ''))
    if not ok:
        failed.append(name)


def load(*parts):
    with open(os.path.join(DATA, *parts)) as fh:
        return json.load(fh)


# ---------------------------------------------------------------- 1. calculator agreement
FLOAT = {'s_rep_frac', 'log2log2_W_paper', 'calls_i', 'calls_ii'}


def norm(k, v):
    """Integers and rationals exact, floats to 6 significant digits (PREREG G1)."""
    if v is None or isinstance(v, bool):
        return v
    s = str(v)
    if k in FLOAT or s.startswith('log2:'):
        t = s[5:] if s.startswith('log2:') else s
        try:
            return ('f', float('%.6g' % float(t)))
        except ValueError:
            return s
    return s


def diff_ab(a, b):
    bad = []
    sa = {s['id']: s for s in a['sets']}
    sb = {s['id']: s for s in b['sets']}
    for i in range(1, 21):
        for k in sorted(set(sa[i]) | set(sb[i])):
            if norm(k, sa[i].get(k)) != norm(k, sb[i].get(k)):
                bad.append((i, k))
    for mode in ('i', 'ii'):
        if a['global'][mode] != b['global'][mode]:
            bad.append(('global', mode))
    for mode in ('i', 'ii'):
        ga, gb = a['ratio_grid'][mode], b['ratio_grid'][mode]
        for j in set(ga) | set(gb):
            if norm('calls_i', ga.get(j)) != norm('calls_i', gb.get(j)):
                bad.append(('grid', mode, j))
    return bad


def section_agreement():
    say('1. Calculator agreement on the published result files')
    a2, b2 = load('round2', 'A_results_v2.json'), load('round2', 'B_results_v2.json')
    bad = diff_ab(a2, b2)
    check('round 2 (PREREG v2): A and B agree on 20 sets, both globals, ratio grids', not bad,
          '%d mismatches' % len(bad))
    g = a2['global']
    check('round 2 mode (i) global: k = 6147 at m = 2049', g['i']['k'] == '6147' and g['i']['m'] == '2049')
    check('round 2 mode (ii) global: k = 3678112681945490815392964531846932031265069, L = 7, q = 2^27',
          g['ii']['k'] == '3678112681945490815392964531846932031265069'
          and g['ii']['m'] == '1226037560648496938464321510615643384072301'
          and g['ii']['L'] == 7 and int(g['ii']['q']) == 2 ** 27,
          'log2 k with q^L labels = %s' % g['ii_labels']['log2_k'])
    win_i = sorted(s['id'] for s in a2['sets'] if s['win_i'])
    win_ii = sorted(s['id'] for s in a2['sets'] if s['win_ii'])
    check('round 2 per-set wins: mode (i) sets 11-20, mode (ii) sets 18 and 20',
          win_i == list(range(11, 21)) and win_ii == [18, 20])

    a1, b1 = load('round1', 'A_results.json'), load('round1', 'B_results.json')
    bad1 = diff_ab(a1, b1)
    check('round 1 (PREREG v1, kept on record): only the log2 log2 W_paper column differs',
          bad1 and all(len(x) == 2 and x[1] == 'log2log2_W_paper' for x in bad1),
          '%d mismatches, all in log2log2_W_paper' % len(bad1))
    check('round 1 mode (i) global under the v1 rule: k = 1539 at m = 513',
          a1['global']['i']['k'] == b1['global']['i']['k'] == '1539')

    va, vb = load('v3', 'v3A_results.json'), load('v3', 'v3B_results.json')

    def flat(x, path=''):
        if isinstance(x, dict):
            for k in x:
                yield from flat(x[k], path + '/' + str(k))
        elif isinstance(x, list):
            for i, y in enumerate(x):
                yield from flat(y, path + '/' + str(i))
        else:
            yield path, x

    fa, fb = dict(flat(va)), dict(flat(vb))
    mism = []
    for p in sorted(set(fa) | set(fb)):
        x, y = fa.get(p), fb.get(p)
        if p.endswith('/ratio') and x is not None and y is not None:
            same = float('%.6g' % float(x)) == float('%.6g' % float(y))
        else:
            same = x == y
        if not same:
            mism.append(p)
    check('viability lane: v3A and v3B agree on 24 variants and both budget tables', not mism,
          '%d mismatches over %d fields' % (len(mism), len(fa)))
    ctrl = [v for v in va['variants'] if (v['rho'], v['pred'], v['window'], v['batch']) == (4, 'P1', 'Wp', 'Bi')]
    check('viability lane control (rho 4, P1, Wp, Bi) reproduces k = 6147 at m = 2049',
          len(ctrl) == 1 and ctrl[0]['butterfly']['k'] == 6147 and ctrl[0]['butterfly']['m'] == 2049)
    best = [v for v in va['variants'] if (v['rho'], v['pred'], v['window'], v['batch']) == (2, 'P2', 'Wf', 'Be')][0]
    check('viability lane best variant (rho 2, P2, Wf, Be): butterfly k = 38, Sussman k = 82',
          best['butterfly']['k'] == 38 and best['sussman']['k'] == 82,
          'window [%s, %s], calls %s' % (best['butterfly']['u'], best['butterfly']['v'], best['butterfly']['calls']))


# ---------------------------------------------------------------- 2. independent recomputation
def ceil_sqrt(n):
    s = isqrt(n)
    return s if s * s == n else s + 1


def window(m):
    """repair.tex window at radix 2: r, mu = m/2, B = ceil(sqrt(2 m r)), [u, v], D_pred, b."""
    r = 0
    while 2 ** r < 2 * m:
        r += 1
    B = ceil_sqrt(2 * m * r)
    mu = Fr(m, 2)
    u, v = math.floor(mu - B), math.ceil(mu + B)
    b = 2
    while b < max(2, v - u):
        b *= 2
    return u, v, b


def tail(m, u, v):
    """Exact fraction of the 2^m shifts whose count lies outside [u, v] (F3), bound 1/(2 m^3) above 10^5."""
    if m > 100000:
        return Fr(1, 2 * m ** 3)
    inside = sum(comb(m, c) for c in range(max(u, 0), min(v, m) + 1))
    return Fr(2 ** m - inside, 2 ** m)


def calls_mode_i(m):
    """PREREG v2: 2 calls per pencil stage; b stages if s_rep = 0, else 4b plus conversions."""
    u, v, b = window(m)
    A = 2 * m
    if u <= 0 and v >= m:
        return Fr(2 * b), A
    return 2 * 4 * b + 4 * tail(m, u, v) * A, A


def calls_mode_ii(m, L, e):
    u, v, b = window(m)
    q = 2 ** e
    D = L * (q - 2) + 2
    t = L // 2
    stage = D * ((1 + e) ** L + Fr(m, q ** (L - t)))
    A = 2 * (m + D - 1)
    return 4 * b * stage + 4 * Fr(1, 2 * m ** 3) * A, A


def gf2_rank(rows, nbits):
    rk = 0
    rows = list(rows)
    for bit in reversed(range(nbits)):
        piv = next((i for i in range(rk, len(rows)) if rows[i] >> bit & 1), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for i in range(len(rows)):
            if i != rk and rows[i] >> bit & 1:
                rows[i] ^= rows[rk]
        rk += 1
    return rk


def brute_drank(L, q):
    """F_2 rank of Gamma(v, w) = 1 - Delta(v, w) = 1 + Delta (mod 2) on {0..q-1}^L."""
    import itertools
    labels = list(itertools.product(range(q), repeat=L))
    rows = []
    for x in labels:
        bits = 0
        for y in labels:
            bits = bits * 2 + ((1 + sum(a != c for a, c in zip(x, y))) % 2)
        rows.append(bits)
    return gf2_rank(rows, len(labels))


def section_recompute():
    say()
    say('2. Independent recomputation (this file\'s own code)')
    first = None
    for m in range(3, 2050, 2):
        c, A = calls_mode_i(m)
        if c < A:
            first = (m, c, A)
            break
    m, c, A = first
    check('mode (i): least winning odd m is 2049, so k = A + m = 6147', m == 2049 and A + m == 6147,
          'calls %.4f against A = %d, ratio (calls + m)/k = %.6f' % (float(c), A, float((c + m) / (A + m))))

    # Control: the round-1 rule (one call per stage, always 4b stages) must give the recorded v1 value instead.
    def calls_v1(m):
        u, v, b = window(m)
        return 4 * b + 4 * tail(m, u, v) * 2 * m, 2 * m
    m1 = next(m for m in range(3, 2050, 2) if calls_v1(m)[0] < calls_v1(m)[1])
    check('control: the round-1 rule (1 call per stage) gives the recorded k = 1539 at m = 513, not 6147',
          m1 == 513 and 3 * m1 == 1539)

    ms = 1226037560648496938464321510615643384072301
    c1, A1 = calls_mode_ii(ms, 7, 27)
    c0, A0 = calls_mode_ii(ms - 2, 7, 27)
    check('mode (ii): m = %d, L = 7, q = 2^27 wins with k = A + m as published' % ms,
          c1 < A1 and A1 + ms == 3678112681945490815392964531846932031265069,
          'A - calls = %.2f, log2 k = %.6f' % (float(A1 - c1), log2(A1 + ms)))
    check('mode (ii): m - 2 with the same L, q does not win', c0 >= A0, 'A - calls = %.2f' % float(A0 - c0))

    cases = [(2, 2), (2, 4), (3, 2), (3, 4), (4, 2), (2, 8), (5, 2)]
    bad = [(L, q) for L, q in cases if brute_drank(L, q) != L * (q - 2) + 2]
    check('D_rank = L(q - 2) + 2 against a brute-force F_2 rank on 7 small (L, q)', not bad, str(bad) if bad else '')

    # Viability lane, track (a): rho = 2, Horner predictor P2 (D = v - u stages), free window, external batch.
    # Calls per row = 2 rho D + 4 t A, A = 2m, t = rows outside [u, v] / 2^m; the full window [0, m] needs one
    # application and no conversions (2 D calls). Cost per entry = calls; butterfly k = 2m; Sussman (3/4)k + 1/4.
    def best_calls(m, rho=2):
        A, best = 2 * m, None
        for u in range(0, m + 1):
            for v in range(u + 1, m + 1):
                D = v - u
                c = Fr(2 * D) if (u, v) == (0, m) else 2 * rho * D + 4 * tail(m, u, v) * A
                if best is None or c < best[0]:
                    best = (c, u, v)
        return best

    win_b = win_s = None
    for m in range(1, 60):
        c, u, v = best_calls(m)
        if win_b is None and c < 2 * m:
            win_b = (m, c, u, v)
        if win_s is None and c < Fr(3, 4) * 2 * m + Fr(1, 4):
            win_s = (m, c, u, v)
        if win_b and win_s:
            break
    check('lean variant (rho 2, P2, Wf, Be) first beats the butterfly at k = 38 (m = 19, window [6, 13])',
          win_b[0] == 19 and (win_b[2], win_b[3]) == (6, 13) and win_b[1] == Fr(154265, 4096),
          'calls %s = %.4f against 38' % (win_b[1], float(win_b[1])))
    check('lean variant first beats Sussman (3/4)k + 1/4 at k = 82 (m = 41)', win_s[0] == 41,
          'calls %.4f against %.2f' % (float(win_s[1]), 0.75 * 82 + 0.25))

    # Track (b): the projector form of one query on two axes.
    # Q = (1/2)(I + X_a + X_b - X_a X_b) on the 4 entries (00, 01, 10, 11) equals I - (1/2) v v^T, v = (1,-1,-1,1).
    def perm(f):
        return [[Fr(int(f(j) == i)) for j in range(4)] for i in range(4)]
    I, Xa, Xb = perm(lambda j: j), perm(lambda j: j ^ 2), perm(lambda j: j ^ 1)
    XaXb = [[sum(Xa[i][k] * Xb[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
    Q = [[(I[i][j] + Xa[i][j] + Xb[i][j] - XaXb[i][j]) / 2 for j in range(4)] for i in range(4)]
    vv = [1, -1, -1, 1]
    P = [[I[i][j] - Fr(vv[i] * vv[j], 2) for j in range(4)] for i in range(4)]

    def program(x):          # straight-line program: 3 gates for s = x0 - x1 - x2 + x3, 4 for the outputs
        s = x[0] - x[1]
        s = s - x[2]
        s = s + x[3]
        return [x[i] - Fr(vv[i], 2) * s for i in range(4)], 7
    ok = Q == P and all(program([Fr(int(i == j)) for i in range(4)])[0] == [P[i][j] for i in range(4)]
                        for j in range(4))
    check('projector stage: Q = I - (1/2) v v^T, computed with 7 gates per 4 entries (7m/4 per entry for m queries)',
          ok)
    budget = [(k, Fr(7 * (k // 2), 4) / 2) for k in (16, 40)]
    check('projector stage at k = 16 and 40 is 7.0 and 17.5 times the butterfly budget of 2 per stage',
          budget[0][1] == 7 and budget[1][1] == Fr(35, 2))

    cod = load('v3', 'codelet.json')
    g16 = min(r['G'] for r in cod['16'])
    g64 = min(r['G'] for r in cod['64'])
    o16 = min(r['O'] for r in cod['16'])
    o64 = min(r['O'] for r in cod['64'])
    exact = all(r.get('exact') for n in ('16', '64') for r in cod[n])
    check('codelets: cheapest recorded circuits G = 71 (N = 16), 524 (N = 64); O = 91, 636; all exact',
          (g16, g64, o16, o64) == (71, 524, 91, 636) and exact,
          'butterfly 64 and 384')
    check('codelets: any predictor stage costs at least (7m/4 + 1) N = 72 > 64 (N = 16), 400 > 384 (N = 64)',
          Fr(7 * 2, 4) * 16 + 16 == 72 and Fr(7 * 3, 4) * 64 + 64 == 400)
    z, u = Fr(1), 5
    interp = z * (1 - 2 * ((u + 2) - u))
    check('predictor alone: the depth-1 interpolant z(1 - 2(c - u)) gives -3z at c = u + 2, relative error 4',
          interp == -3 * z and abs(interp - z) / abs(z) == 4)


# ---------------------------------------------------------------- 3. digits and atoms
def section_scale():
    say()
    say('3. Size of the crossover against physical counts')
    d = len(str(2 ** 6147))
    check('2^6147 has 1,851 decimal digits', d == 1851, 'log10 2^6147 = %.2f' % (6147 * log10(2)))
    check('2^38 = 274,877,906,944 and 2^40 = 1,099,511,627,776', 2 ** 38 == 274877906944 and 2 ** 40 == 1099511627776)
    # Same constants as src/lead/physics.py (CODATA 2018, IAU 2015, Planck 2018).
    mu = 1.66053907e-27
    earth = 5.9722e24 / (25.5 * mu)
    G, H0, h = 6.67430e-11, 67.4e3 / 3.0857e22, 0.674
    rho_b = 0.02237 / h ** 2 * 3 * H0 ** 2 / (8 * pi * G)
    R = 46.5e9 * 9.4607e15
    universe = rho_b * 4 / 3 * pi * R ** 3 / mu * ((1 - 0.245) / 1.008 + 0.245 / 4.0026)
    lu, le = log10(universe), log10(earth)
    check('atoms in the observable universe about 7.31 x 10^79 (80 digits)',
          abs(universe / 7.31e79 - 1) < 0.002 and math.floor(lu) + 1 == 80, 'log10 = %.2f' % lu)
    check('atoms in the Earth about 1.41 x 10^50 (51 digits)', math.floor(le) + 1 == 51, 'log10 = %.2f' % le)
    check('pixels in a 12-megapixel photo: 12,000,000 has 8 digits', len(str(12000000)) == 8)
    ratio = 6147 * log10(2) / lu
    check('2^6147 lies between (atoms)^23 and (atoms)^24', 23 * lu < 6147 * log10(2) < 24 * lu,
          'log10 2^6147 / log10 atoms = %.2f' % ratio)


def section_toys():
    say()
    say('4. Exact toy')
    r = subprocess.run([sys.executable, '-I', os.path.join(HERE, 'src', 'toy', 'check.py')],
                       capture_output=True, text=True)
    tailtxt = r.stdout.strip().splitlines()[-1] if r.stdout.strip() else ''
    check('m = 3 toy over F_65537: 1,000 batches exact, controls fail (src/toy/check.py)',
          r.returncode == 0 and 'PASS' in r.stdout and 'FAIL' not in r.stdout, tailtxt)


def main():
    say('R027 verify.py, python %s' % sys.version.split()[0])
    say()
    section_agreement()
    section_recompute()
    section_scale()
    section_toys()
    say()
    say('ALL PASS' if not failed else 'FAILED: %d check(s)' % len(failed))
    os.makedirs(os.path.join(HERE, 'results'), exist_ok=True)
    with open(os.path.join(HERE, 'results', 'verify.txt'), 'w') as fh:
        fh.write('\n'.join(lines) + '\n')
    sys.exit(1 if failed else 0)


if __name__ == '__main__':
    main()
