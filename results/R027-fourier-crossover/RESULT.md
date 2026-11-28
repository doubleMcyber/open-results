# Where the November Fourier construction first beats the butterfly

## Summary

The preprint "The logarithmic exponent of finite Fourier transforms" is in OpenAI's openai/math repository
(path `preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026`, last commit on that path
`92b516ef8e2abf66c3db7aa31438d3010bc7956f`, 2026-11-25 UTC):
https://github.com/openai/math/tree/92b516ef8e2abf66c3db7aa31438d3010bc7956f/preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026.
The paper is credited to OpenAI; the openai/math README says it was produced by an unreleased internal OpenAI
model. It proves that the least number of two-input linear gates for a finite abelian Fourier transform of order N
is N (log N)^(1/2+o(1)): at least c N sqrt(log N) for every circuit, and at most C_eps N (1 + log N)^(1/2+eps) by an
explicit construction. Nothing here questions the theorem, its asymptotic content or its Lean proof.

This entry counts gates for that construction on the Walsh-Hadamard transform of size N = 2^k and finds the least k
at which it uses fewer gates than the radix-2 butterfly (k 2^k gates). Under rules that favour the construction at
every unstated constant:

| Mode | First win | Argmin | Margin |
|---|---|---|---|
| (i) routing free, 2 axis calls per pencil stage | k = 6147 | m = 2049, b = 512 | 4096 calls against A = 4098; ratio 0.999675 |
| (ii) the paper's routing formula, C = 1 | k = 3678112681945490815392964531846932031265069 (log2 k = 141.399946) | m = 1226037560648496938464321510615643384072301, L = 7, q = 2^27 | 1.66 calls; m - 2 fails by 1.46 |

Both values are lower bounds on the crossover of the construction as written. A separately preregistered second
lane tested six routes to usefulness in nine settings at N <= 2^40 and found none. All counts were produced by AI
agents (Claude Opus 5.5 and Claude Sonnet 5.5). No human expert has reviewed them.

## Model and rules

The rules were fixed in `prereg/PREREG.md` before any count and amended once, in `prereg/PREREG_v2.md`, after the
first round and before the second. Line citations below are to the paper's TeX files, whose SHA-256 sums are in
`paper/SHA256SUMS`. The TeX itself is not included.

Gates. A gate forms a u + b v from two available values with arbitrary a, b in the field (intro.tex). An output may
select and scale one value at no cost. The field is C, so every root the construction asks for is present. All
counts are at radix l = 2.

Baseline. The radix-2 butterfly uses k 2^k gates on 2^k entries, that is k gates per entry.

Cost of the construction. One one-bit axis call costs 1 gate per entry. A template with parameter m (odd) has A
active bits and s inactive bits, k = A + s. Its cost per entry is (calls per row) + s, the s inactive bits being
transformed by butterflies at s gates per entry. The construction wins at k when this is below k. Once a template
wins, it keeps winning at every larger k by handing the extra bits to butterflies, so "first win" is well defined.

What is free (rule F1). Every gate outside the axis calls: pencil-stage row mixing, pointwise maps, monomial maps,
reindexings, phases, padding, table lookups, and the recursion constant.

Batch floor (F2). The headline batch is W = 2^m, every shift in (Z/2)^m used once. The paper's matrix-root lemma
multiplies this by b^h. That value, W_paper = 2^m b^h, is reported as a secondary column only (log2 log2 W_paper is
about 502 at m = 513). Using it would raise k enormously.

Repair rows (F3). The fraction of shifts needing spectral repair is the exact binomial tail outside the window
[u, v] for m <= 10^5, and the paper's bound 1/(2 m^3) above that. The window parameters r, mu, B, u, v, D_pred and b
are those of repair.tex. The repair uses (l + 2) b = 4b pencil stages, or b stages when no row needs repair
(repair.tex line 199). Each full-row spectral conversion costs 2d calls (kernel.tex), 4 per repaired row.

Mode (i), routing free. Each pencil stage costs 2 calls per row, the cost of one query's endpoint transforms
(kernel.tex lines 195-200), with no auxiliary axes: A = 2m.

Mode (ii), routing formula. Each pencil stage costs C D_rank ((1 + log2 q)^L + m q^-(L - t)) calls per row with
C = 1 and t = floor(L/2), where D_rank = L(q - 2) + 2 is the F_2 rank of the paper's matrix Gamma on {0..q-1}^L, and
A = 2(m + D_rank - 1). C = 1 is below the text's own charge, so it favours the construction.

Search. Mode (i) over odd m up to 10^6; mode (ii) over odd m up to 2^400, L in [2, 64], q = 2^e with e in [1, 256].
Each calculator argued in its notes why its search is exhaustive (monotonicity inside intervals of constant b and r;
branch and bound for the mode (ii) ratio grid at j >= 142).

## The two crossovers

Mode (i): k = 6147. At m = 2049 the window gives b = 512, so 4b = 2048 pencil stages cost 4096 calls, and the repair
conversions add about 1.2 x 10^-20 calls. A = 4098 and s = 2049. The construction uses about 6145.0 gates per entry against
the butterfly's 6147, a ratio of 0.999675. Every smaller odd m has 8b >= 2m, or 2b >= 2m when no row needs repair.
The nearest miss below is m = 61 (k = 183, ratio 1.033), in the range where no row needs repair.

Mode (ii): k = 3678112681945490815392964531846932031265069, about 3.68 x 10^42 and 2^141.399946, at
m = 1226037560648496938464321510615643384072301, L = 7, q = 2^27. The argmin is unique. The construction wins there
by 1.66 calls, and m - 2 with the same L and q loses by 1.46. If the batch also counts the q^L labels (W = 2^m q^L),
k grows by 7 x 27 = 189 and log2 k is still 141.399946.

Per preregistered parameter set, mode (i) wins for sets 11 to 20 and mode (ii) for sets 18 and 20
(`data/round2/A_results_v2.json`).

`figures/crossover.png` shows, for each template m, the ratio of construction gates to butterfly gates at its own
size k = A + m, with the best (L, q) in mode (ii). The curves are sawtooth because b jumps at powers of two. The
curve data (`data/round2/envelope_*.csv`) come from a third, floating-point implementation of the same formulas
(`src/lead/envelope.py`), which matches calculator A's call counts on all 20 sets to 3 x 10^-11 relative. The two
crossover points are plotted at their exact values.

## The round-1 rule change, kept on record

Round 1, under `prereg/PREREG.md`, charged one call per pencil stage in mode (i). Both calculators then found
k = 1539 at m = 513, and they agreed on every column except one (calculator B took one logarithm too many in
log2 log2 W_paper; `data/round1/diff_v1.txt`). Calculator A then pointed to repair.tex line 199: when no row needs
repair, one predictor application suffices. With the exact tail no row needs repair for small m, and the one-call
rule then produced a "win" at m = 17, k = 51. That win is an artifact. One call charges a pencil stage less than one
query's endpoint transforms cost in the paper's own count (kernel.tex lines 195-200), so the v1 rule is not a valid
floor. `prereg/PREREG_v2.md` fixed mode (i) at 2 calls per stage and adopted the line-199 clause for both modes. It
was committed before round 2 ran. The round-1 results are in `data/round1/` and are a different measurement from
round 2; they are not compared as the same quantity. Mode (ii) did not change between rounds.

## Two-calculator agreement

Calculators A (`src/A/`) and B (`src/B/`) were written by two Claude Opus 5.5 agents in separate sessions. Each
fetched the TeX itself, ran Python with `-I`, and saw neither the other's work nor the lead's notes before
submitting. Under the round-2 rules they agree on every column of the 20 shared parameter sets, both global least-k
values with their argmins, and the ratio grids: integers and rationals exactly, floats to 6 significant digits
(gate G1). `verify.py` repeats this comparison on the published files and finds 0 mismatches. It also recomputes the
mode (i) crossover from its own code, checks the mode (ii) argmin and the m - 2 miss with exact rationals, and
checks the D_rank closed form against a brute-force rank.

## The m = 3 exact toy

A Claude Sonnet 5.5 agent implemented the paper's m = 3 example (`src/toy/`): over F_65537, window [1, 2], linear
predictor, 2 of 8 shifts repaired, Hermite repair with a 4-row spectral table. On 1,000 random batches (512,000
entries, seed 20261127) the repaired output equalled F = Q_1 Q_2 Q_3 exactly, checked against F computed through the
butterfly. With the repair dropped, P X and g(P) X were each wrong on 800 of 800 ordinary rows of the 100 control
batches. The toy shows exactness only and no gate saving: its window is the paper's illustration, while the
theorem's own window at m = 3 is [-4, 7]. Output: `data/logs/toy_check_output.txt`.

## Viability lane: six routes, nine settings

A second question was whether any variant of the construction is useful at sizes in use today. Six routes were
preregistered in `prereg/PREREG_v3.md` before any count of record. A route passes with a concrete setting where a
variant uses fewer operations than the best published method at some N <= 2^40 under that setting's cost model,
confirmed by two blind calculators and an exact small check. No route passed. The nine settings are exact
Walsh-Hadamard transforms, video-encoder codelets, CKKS bootstrapping in FHE, Goldilocks and BabyBear NTTs in
zero-knowledge provers, the predictor used alone as an approximate transform, distributed 3D FFTs, GF(2)[x]
products, MPC parity, and disk or tape transposes.

Baselines: the butterfly, k gates per entry; and Sussman's circuit (github.com/jacobalansussman/wht-fewer-operations,
self-reported), (3/4) k + 1/4 weighted gates per entry with doublings free, 304 gates at N = 64.

### R1. Lean construction for the batched exact Walsh-Hadamard transform (killed)

Variants: rho = 2, 3 or 4 predictor applications in the repair (the rho = 2 repair divides by p_i - z and needs a
field); the paper's predictor P1 or a Horner predictor P2 with D = v - u stages; the paper's window Wp or a free
window Wf; an internal batch Bi (k = 3m) or an external batch Be of 2^m independent transforms (k = 2m). All 24
combinations ran in calculators v3A (`src/v3A/`, Opus) and v3B (`src/v3B/`, Sonnet), blind to each other.

Track (a), favourable count (mode (i) rules: gates outside calls free, 2 calls per stage). The two calculators agree
on every integer and rational in all 24 variants and both budget tables. The control, rho 4, P1, Wp, Bi, reproduces
k = 6147 at m = 2049.

| Variant | Beats the butterfly at k | Beats Sussman at k |
|---|---|---|
| rho 2, P2, Wf, Be | 38 (m = 19, window [6, 13]) | 82 |
| rho 2, P2, Wf, Bi | 57 | 123 |
| rho 2, P1, Wf, Be | 40 | 92 |
| rho 3, P2, Wf, Be | 92 | 192 |
| rho 4, P2, Wf, Be | 172 | 352 |
| rho 4, P1, Wp, Bi (the paper's, control) | 6147 | none for m <= 3000 |

The tuned variants move the routing-free crossover against the butterfly from 2^6147 to 2^38, with 2^19 transforms
batched (2^57 for a single array). At k = 38 the best variant uses 154265/4096 = 37.66 calls per entry against 38.
Against Sussman nothing wins at k <= 40.

Track (b), realisable stage. A win at k <= 40 needs each pencil stage to cost at most beta(k) gates per entry: 2
against the butterfly (2.086 at k = 40 for rho = 2) and about 1.51 to 1.53 against Sussman. Calculator v3A built and
checked stage circuits exactly at m = 2, 3, 4. With each query through its own transforms a stage costs 3m. Greedy
common-subexpression elimination gives 4.5, 6.25 and 9 at m = 2, 3, 4. The paper's free-rectangle sharing at its
smallest labels gives 9m + 8. The cheapest is a projector form, Q_j = I - (1/2) v v^T with v = (1, -1, -1, 1) on the
two axes of query j, at 7 gates per 4 entries, so 7m/4 per entry for m queries. At k = 16 to 40 that is 7.0 to 17.5
times the butterfly budget and 9.1 to 23.1 times Sussman's. The repair's dense spectral checks would add about
1.3 x 10^5 gates per entry at m = 19 (v3B's estimate). The kill mark is met: for every k <= 40 the cheapest
realisable stage found exceeds beta(k). No lower bound on stage cost was proved.

Exact check G2' (`src/v3toy/`, Sonnet): the rho = 2 and rho = 3 repairs with P2, applied to the true queries,
equal F = prod_j Q_j on every batch in 50 runs mod 65537 (m = 3 to 6) and 10 over Q (m = 3). Both controls fail on
every batch that needs repair. 28 extra runs forcing the p_i = z branch were all exact.

### R2. Fixed 16- and 64-point codelets for video SATD (killed)

Calculator v3codelet (`src/v3codelet/`, Sonnet) built construction-style circuits for every window and both batch
options, ran a common-subexpression optimiser, and checked each circuit exactly on all N basis vectors. G counts
two-input gates (Sussman's weighted model); O counts every add, subtract and non-unit constant multiply.

| Size, model | Cheapest found | Butterfly | Sussman |
|---|---|---|---|
| N = 16, G | 71 | 64 | 52 |
| N = 16, O | 91 | 64 | |
| N = 64, G | 524 | 384 | 304 |
| N = 64, O | 636 | 384 | 384 |

Relaxations (one global scale free, a merged repair) reach 67 and 520 gates, still above the butterfly. The same
optimiser reproduces H_16 and H_64 at butterfly cost. With the 7m/4 stage, any window with a predictor stage costs
at least (7m/4 + 1) N, which is 72 at N = 16 and 400 at N = 64.

### R3. CKKS CoeffToSlot in FHE bootstrapping (dominated)

The slot map is a twisted cyclic DFT, not a product of axis queries, so the construction reaches it only through
its Part 3 route (a Newton factorisation and two dense Toeplitz layers). The baseline is the library default
(Lattigo depth 4 or 2, OpenFHE budget 4) priced by the worker's baby-step giant-step model, because the published
tables returned HTTP 403. At 2^16 slots the baseline costs 76, 42 and 36 key switches at 2, 3 and 4 levels. The
construction's best points cost 1020 key switches at 2 levels and 368 at 8. Every point uses more key switches than
the baseline at equal or fewer levels. The preregistered kill wording ("levels exceed the baseline's") is not met
by the 2-level points, so R3 is recorded as dominated at every point rather than killed by the letter. The 16-slot
simulation matches the formulas to 1.5 x 10^-13. Code: `src/v3fhe/fhe.py`.

### R4. Predictor without repair (killed)

The certificate, fixed before computing, was relative L2 error at most 2^-8. With the 7m/4 stage only Horner depth
D = 1 is cheaper than the butterfly (10.5 against 12 gates per entry at k = 12). An input on the first count outside
the window has relative error exactly 2^(D+1), which is 4 at D = 1: the interpolant z(1 - 2(c - u)) gives -3z at
c = u + 2. Only the full window [0, 6] meets the certificate, at 63 gates per entry. Code: `src/v3misc/r4.py`.

### R5. Goldilocks and BabyBear NTTs (killed)

Prover butterflies need no multiplications by themselves, so the construction has nothing to remove. The cyclic
group goes through Part 3: about 3 multiplications per entry for the Newton diagonals and at least 8 for each of two
Toeplitz layers, so at least 19 per entry at every N from 2^20 to 2^30. The baselines are radix-2 at (log2 N)/2,
that is 10 to 15, Plonky3 at 9 to 14, and Ingonyama's radix-64 at 3.28 to 4.92. An exact run at N = 1024 used 23.1
multiplications per entry against 1.53 (Goldilocks) and 43.0 against 4.0 (BabyBear), with 8.8 times the additions.
Code: `src/v3fhe/ntt.py`.

### R6. Remaining settings (all killed)

- Distributed 3D FFT: Koopman and Bisseling's FFTU sends 16, 64, 16 and 128 words across the cut in the tested
  cases. Each equals rank F[B, A] = |A||B|/N, a lower bound for any linear algorithm (`src/v3misc/r6_fft.py`).
- GF(2)[x] products (BIKE, HQC, Binius): the packing rule has no parameters below about 1.13 x 2^18 bits, which
  excludes BIKE and HQC. From 2^19 to 2^40 the favourable count is at least 4.04 times Chen et al.'s Algorithm 4, a
  model count (`src/v3misc/r6_gf2.py`).
- MPC parity: Catrina and de Hoogh's Mod2 costs one multiplication by a public value and one opening for any m. An
  exact polynomial route has degree m and needs at least ceil(log2 m) multiplications (`src/v3misc/r6_parity.py`).
- Disk or tape transposes: the table bound forces the full window, so the construction needs at least m passes,
  while tiling needs 1 and the Aggarwal-Vitter method at most 2 under a tall cache. The short-cache case was not
  settled (`src/v3misc/r6_swap.py`).

### What the lane leaves open

The theorem itself. Sizes beyond 2^40: the favourable count with routing free crosses the butterfly at 2^38 per
transform with 2^19 transforms batched, but the count with realisable stages does not cross by 2^40 and has no
computed crossover. Stage circuits cheaper than 7m/4 gates per entry: a stage near 2 gates per entry would reopen
R1, and none was found. Odd prime-power groups other than the NTT fields, polynomial multiplication outside GF(2),
and quantum circuit counts were not examined.

## Atom-count comparison

`src/lead/physics.py` estimates atom counts from published constants (CODATA 2018, IAU 2015, Planck 2018 with a
comoving radius of 46.5 billion light years and baryons as hydrogen and helium; the Earth's mean atomic mass of
25.5 u is an estimate). `figures/digits.png` draws the digit counts. It has no script in this entry; `verify.py`
recomputes each of its numbers.

| Quantity | Value | Decimal digits |
|---|---|---|
| Pixels in a 12-megapixel photo | 1.2 x 10^7 | 8 |
| Atoms in the Earth | about 1.41 x 10^50 | 51 |
| Atoms in the Sun | about 9.32 x 10^56 | 57 |
| Atoms in the observable universe | about 7.31 x 10^79 | 80 |
| First mode (i) crossover, 2^6147 | 10^1850.43 | 1,851 |

1850.43 / 79.86 = 23.17, so 2^6147 exceeds the universe's atom count raised to the 23rd power and falls short of
its 24th power. For scale on the other end, 2^38 = 274,877,906,944 entries occupy 2.2 x 10^12 bytes at 8 bytes per
entry, and 2^40 is about 1.1 x 10^12. A large consumer drive of tens of terabytes holds about 10^13 bytes; that is a
rounded illustration, not a measured figure.

## Statements in the X thread

The thread that links here makes the statements below. Each is supported as indicated.

| Statement | Where |
|---|---|
| The paper proves roughly N sqrt(log N) operations, below the FFT's N log N | Summary (the theorem's N (log N)^(1/2+o(1)); the FFT result is Cooley and Tukey, 1965, cited in the paper) |
| The theorem holds; the result is no flaw in the paper | Summary; the theorem and Lean proof are not questioned |
| Data movement and bookkeeping were free | Model and rules, F1 |
| Two separately built calculators got exactly the same answer | Two-calculator agreement |
| First win at 2^6147, about 1 followed by 1,850 zeros; more than the universe's atoms to the 23rd power | The two crossovers; Atom-count comparison |
| A leaner variant drops the break-even to 2^38, about 275 billion entries | R1 track (a); this is against the butterfly only, routing free, 2^19 transforms batched |
| The cheapest step built costs 7 to 17 times more than 2^38 assumes | R1 track (b): 7.0 to 17.5 times the budget at k = 16 to 40 |
| Sussman's circuit beats the new method at every size tried, up to about a trillion entries | R1 track (a): no variant beats Sussman at k <= 40 (2^40 = 1.1 x 10^12) |
| It lost in all nine settings | Viability lane |
| A file would need about 10^1850 entries; a large drive holds about 10^13 bytes | Atom-count comparison (the drive size is a rounded illustration) |

The construction's advantage over N log N is asymptotic. At every size counted here the butterfly uses fewer gates
than the construction, and "faster than the FFT" in the theorem's sense does not mean faster on a computer.

## Limits

- These are gate counts in the stated model, not runtimes or memory. Data movement is not counted.
- Both crossovers are lower bounds for the construction as written, under favourable rules (gates outside axis
  calls free, the floor batch, C = 1). Both sit on a knife edge: mode (i) wins by 2 calls in 4098 and mode (ii) by
  1.66 calls, so a small change in the accounting can move them a long way.
- The D_rank closed form was checked by brute force only for small cases (q <= 16 by calculator A, 15 cases by B,
  L <= 12 and q <= 64 by the lead), while the mode (ii) argmin uses q = 2^27.
- The ratio grid models one recursion level. Recursion only helps above the crossover, so the least k is unaffected.
- PREREG_v2's motivation text says no row needs repair for every odd m <= 69. That holds except at m = 63 (u = 1),
  as both calculators flagged. No win changes.
- The viability counts are best-found circuits and costs, not lower bounds. The codelet counts come from one worker,
  with no second blind count (a kill does not require one by the preregistration). The codelet search is randomized
  and time-budgeted, so reruns do not reproduce it gate for gate, and the N = 16 record was made with an earlier
  revision of `src/v3codelet/codelet.py`. The 7m/4 stage is exact only at m = 2, 3, 4.
- The FHE baseline is modelled with the worker's baby-step giant-step formulas because the published tables returned
  HTTP 403. The GF(2)[x] comparison is a model count, and the short-cache transpose case is open.
- Sussman's count is self-reported in a repository and has not been refereed.
- The counts were produced by AI agents with no human expert review.

## Files

- `verify.py`: cheap checks, standard library only; output in `results/verify.txt`.
- `results/RERUN.md`: how to rerun every calculator and check.
- `src/A/`, `src/B/`: crossover calculators A and B (round 1 `calc.py`, round 2 `calc_v2.py`).
- `src/toy/`: the m = 3 exact toy.
- `src/v3A/`, `src/v3B/`, `src/v3toy/`, `src/v3codelet/`, `src/v3fhe/`, `src/v3misc/`: the viability lane.
- `src/lead/`: the comparison scripts `diff_ab.py` and `diff_ab_v2.py`, the lead's spot checks `check.py` and
  `check3.py`, `envelope.py`, `figure.py` and `physics.py`.
- `src/rerun.py`: runs a calculator set in a scratch folder and compares its output with `data/`.
- `data/round1/`, `data/round2/`: calculator results, the A-B diff of round 1 and the figure's envelope data.
- `data/v3/`: viability lane results. `data/logs/`: outputs of the two exact toys.
- `figures/crossover.png`, `figures/digits.png`.
- `prereg/`: the three preregistrations, copied verbatim. In the working repository they were committed as
  `PREREG.md` 7bf340283fafdc8113f7f55954bdffacf471b305 (before any count), `PREREG_v2.md`
  6faa5131be2311c4f6fc7c8b01b40c501d0ab306 (after round 1, before round 2), and `PREREG_v3.md`
  52347159e5e40960a4039646e2ae4bedaa07202b (before any count of record), with its header time corrected from 20:35
  to 20:10 PST in 6177f515047a668e53fa5a2c2a77b3d069408be2. They mention internal folders and notes that are not
  published here.
- `paper/SHA256SUMS`: SHA-256 sums of the 12 TeX files the calculators counted from.
