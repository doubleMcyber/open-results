"""Checks for toy.py. Run: python3 -I check.py"""
import hashlib
import importlib.util
import os
import platform
import random
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
spec = importlib.util.spec_from_file_location("toy", os.path.join(HERE, "toy.py"))
toy = importlib.util.module_from_spec(spec)
spec.loader.exec_module(toy)

p, W, N = 65537, 8, 64
SEED = 20261127
BATCHES = 1000
CONTROL_BATCHES = 100
failures = []


def require(ok, message):
    if not ok:
        failures.append(message)
        print("FAIL:", message)


# Oracle, written separately from toy.py.
def wht(v):
    if len(v) == 1:
        return v
    h = len(v) // 2
    a, b = wht(v[:h]), wht(v[h:])
    return [(x + y) % p for x, y in zip(a, b)] + [(x - y) % p for x, y in zip(a, b)]


def parity(n):
    return -1 if bin(n).count("1") % 2 else 1


F_SIGN = [parity((nu >> 3) & (nu & 7)) for nu in range(N)]   # (-1)^{X.Z}
INV64 = pow(64, -1, p)


def F_direct(row):
    hat = [s * v % p for s, v in zip(F_SIGN, wht(row))]
    return [v * INV64 % p for v in wht(hat)]


def basis(n):
    return [int(t == n) for t in range(N)]


def random_batches(count):
    rng = random.Random(SEED)
    for _ in range(count):
        yield [[rng.randrange(p) for _ in range(N)] for _ in range(W)]


print("python", platform.python_version(), platform.machine(), "isolated", sys.flags.isolated)
for name in ("toy.py", "check.py", "src/repair.tex", "src/kernel.tex"):
    if not os.path.exists(os.path.join(HERE, name)):   # TeX not shipped; see paper/SHA256SUMS in the entry
        print("sha256 (file absent)", name)
        continue
    with open(os.path.join(HERE, name), "rb") as fh:
        print("sha256", hashlib.sha256(fh.read()).hexdigest(), name)
print("p =", p, "seed =", SEED, "H nodes =", toy.NODES)

print("\n== 0. structure ==")
for n in range(N):
    expected = [parity(nu & n) % p for nu in range(N)]
    require(wht(basis(n)) == expected and toy.butterfly(basis(n)) == expected,
            f"butterfly differs from (-1)^(nu.n) at column {n}")
require(len(set(toy.SHIFTS)) == W, "shifts are not all distinct")
print("A_0 diagonal:", [v if v <= p // 2 else v - p for v in toy.A0])
for j in range(3):
    print(f"A_{j+1} diagonal:", [v if v <= p // 2 else v - p for v in toy.A[j]])
bad_counts = set()
for nu in range(N):
    k = tuple(((nu >> (5 - j)) & 1) * ((nu >> (2 - j)) & 1) for j in range(3))
    require(k == toy.K[nu], f"exponent mismatch at {nu}")
    eig = [v * INV64 % p for v in wht(basis(nu))]            # S^{-1} e_nu
    image = toy.apply_P([eig] * W)
    z = F_SIGN[nu] % p
    J = []
    for i, beta in enumerate(toy.SHIFTS):
        c = sum((k[j] + beta[j]) % 2 for j in range(3))
        pi = (-1) ** sum(beta) * (2 * c - 3) % p
        require(image[i] == [pi * v % p for v in eig], f"pencil multiplier nu={nu} row={i}")
        if not 1 <= c <= 2:
            J.append(i)
            require(pi != z, f"predictor unexpectedly exact outside window nu={nu} row={i}")
        else:
            require(pi == z, f"predictor wrong inside window nu={nu} row={i}")
    require(J == toy.bad_rows(k), f"J mismatch nu={nu}")
    bad_counts.add(len(J))
require(bad_counts == {2}, "|J| is not 2 everywhere")
print("pencil multipliers match (-1)^|beta|(2c-3) at all 64 frequencies; |J| values:", bad_counts)
for k in ((0, 0, 0), (0, 0, 1)):
    print("shifts outside window at k =", k, ":",
          ["".join(map(str, toy.SHIFTS[i])) for i in toy.bad_rows(k)])
for z in (1, p - 1):
    require(toy.g(z) == z, "g(z) != z")
    require(all(toy.D(z, y) == -(y + 2 * z) * toy.INV2 % p for y in range(p) if y != z),
            "D_z differs from the polynomial quotient -(y + 2z)/2")
print("D_z(y) = -(y + 2z)/2 for z = +-1 and every y != z")
print("distinct spectral table matrices:",
      len({str(t) for t in toy.TABLES.values()}), "of size",
      f"{len(toy.TABLES[(0,0,0)])}x{len(toy.TABLES[(0,0,0)][0])}")

print("\n== 1. repaired output equals F X ==")
seen_counts = set()
bad_batches = bad_entries = 0
for X in random_batches(BATCHES):
    for key in toy.COUNT:
        toy.COUNT[key] = 0
    out = toy.repaired_product(X)
    seen_counts.add(tuple(toy.COUNT[key] for key in ("P", "forward", "inverse", "query_row")))
    want = [F_direct(row) for row in X]
    wrong = sum(a != b for ra, rb in zip(out, want) for a, b in zip(ra, rb))
    bad_entries += wrong
    bad_batches += wrong > 0
    require(len(out) == W and all(len(r) == N for r in out), "output shape")
print(f"batches: {BATCHES}, entries compared: {BATCHES * W * N}")
print(f"inexact batches: {bad_batches}, inexact entries: {bad_entries}")
require(bad_batches == 0, "repaired output differs from F X")
for n_P, fwd, inv, q in sorted(seen_counts):
    print(f"per batch: P applications = {n_P}, forward = {fwd}, inverse = {inv}, "
          f"full row conversions = {fwd + inv}")
    print(f"per batch, not in that total: {q} single-row query applications inside P, "
          f"each one forward and one inverse butterfly")
require(seen_counts == {(4, 4, 4, 96)}, f"unexpected operation counts {seen_counts}")

print("\n== 2. F = 2^-3 D_2^{tensor 6} up to signs and half exchange ==")
columns = []
for n in range(N):
    col = basis(n)
    for j in (2, 1, 0):
        col = toy.query(j, col)
    require(col == F_direct(basis(n)), f"Q1 Q2 Q3 differs from direct F on e_{n}")
    columns.append(col)
for start in range(0, N, W):
    out = toy.repaired_product([basis(n) for n in range(start, start + W)])
    require(out == columns[start:start + W], f"repaired program differs on basis block {start}")
print("Q1 Q2 Q3, direct F and the repaired program agree on all 64 basis vectors")
swap = [((n & 7) << 3) | (n >> 3) for n in range(N)]


def solve_signs(perm):
    """Find d_out, d_in with F[o][n] = 2^-3 d_out[o] (-1)^{o.perm(n)} d_in[n]."""
    R = [[8 * columns[n][o] * parity(o & perm[n]) % p for n in range(N)] for o in range(N)]
    if any(v not in (1, p - 1) for row in R for v in row):
        return None
    R = [[1 if v == 1 else -1 for v in row] for row in R]
    d_in = R[0]
    d_out = [R[o][0] * R[0][0] for o in range(N)]
    if any(R[o][n] != d_out[o] * d_in[n] for o in range(N) for n in range(N)):
        return None
    return d_out, d_in


found = solve_signs(swap)
require(found is not None, "no diagonal signs for the half exchange")
require(solve_signs(list(range(N))) is None, "identity permutation should not fit")
if found:
    d_out, d_in = found
    print("F[o][n] = 2^-3 * d_out[o] * (-1)^(o . perm(n)) * d_in[n], all 4096 entries")
    print("index = 8x + y (input: 8s + t); perm(8s + t) = 8t + s")
    for start in range(0, N, 8):
        print(f"  perm[{start:2d}..{start+7:2d}] =", swap[start:start + 8])
    for label, d in (("d_out", d_out), ("d_in", d_in)):
        print(f"{label} (rows: high half 000..111, columns: low half 000..111)")
        for hi in range(8):
            print(f"  {hi:03b}  " + " ".join("+" if d[8 * hi + lo] == 1 else "-" for lo in range(8)))
    formula = [parity((n >> 3) & (n & 7)) for n in range(N)]
    require(d_out == formula and d_in == formula, "signs differ from (-1)^(x.y)")
    print("d_out[x,y] = (-1)^(x.y) and d_in[s,t] = (-1)^(s.t):",
          d_out == formula and d_in == formula)
    print("identity permutation with any diagonal signs: does not fit")

print("\n== 3. negative controls (repair dropped) ==")
for label, pick in (("P X alone", 0), ("g(P) X alone", 1)):
    wrong_rows = wrong_entries = spectral_wrong = outside_J = 0
    for X in random_batches(CONTROL_BATCHES):
        out = toy.g_of_P(X)[pick]
        for i, row in enumerate(X):
            want = F_direct(row)
            diff = [(a - b) % p for a, b in zip(out[i], want)]
            wrong_rows += any(diff)
            wrong_entries += sum(map(bool, diff))
            for nu, v in enumerate(wht(diff)):
                if v:
                    spectral_wrong += 1
                    outside_J += i not in toy.bad_rows(toy.K[nu])
    print(f"{label}: wrong rows {wrong_rows}/{CONTROL_BATCHES * W}, "
          f"wrong ordinary entries {wrong_entries}/{CONTROL_BATCHES * W * N}, "
          f"wrong (row, frequency) pairs {spectral_wrong}/{CONTROL_BATCHES * W * N}, "
          f"of which outside J: {outside_J}")
    require(wrong_rows > 0, f"{label} was not detected as wrong")
    require(outside_J == 0, f"{label} errs outside J")

print("\nRESULT:", "PASS" if not failures else f"FAIL ({len(failures)} failures)")
sys.exit(1 if failures else 0)
