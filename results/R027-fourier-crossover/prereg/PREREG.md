# QC29 PREREG: the crossover number (lead 1, written 2026-11-27 PST, committed before any count)

Question. At what transform size N = 2^k does the construction of "The logarithmic exponent of finite Fourier
transforms" (openai/math, preprints/The-logarithmic-exponent-of-finite-Fourier-transforms-November-24-2026, build/*.tex,
last commit on that path 92b516ef8e2abf66c3db7aa31438d3010bc7956f, 2026-11-25 UTC) first use fewer gates than the
radix-2 butterfly for the Walsh-Hadamard transform D_2^{tensor k}?

All counts are at radix l = 2. Notation follows the TeX. Two symbols collide in the paper and are kept apart here:
D_pred = v - u is the predictor width of repair.tex; D_rank = rank of Gamma over F_l is the auxiliary dimension of
kernel.tex.

## Cost model

1. Gates are the paper's weighted two-input linear gates (intro.tex: one gate forms a u + b v with arbitrary a, b in K;
   an output may select and scale one input or gate value at no cost). The field K is C (or any field holding every
   root the construction asks for), so no cyclotomic extension is needed and the extension rank is 1.
2. Baseline: the radix-2 butterfly uses exactly k 2^k gates on 2^k entries, that is k gates per entry.
3. One axis call with f = 1 (a single-bit D_2 applied to every pair of a work row) costs 1 gate per entry. A call on f
   bits costs T(f) per entry, with T(f) = f (butterfly child) below the crossover.
4. Construction cost per entry at one recursion level, with A f active bits and s inactive bits (k = A f + s):
   cost(k) = (calls per row) * pad * T(f) + s, where pad = ceil(2^s / W) * W / 2^s is the exact padding factor
   (kernel.tex, "The finite saving and recursion"; binary.tex, padding display) and the s inactive bits are
   transformed by butterflies at s gates per entry, as in the baseline. The construction wins at k when cost(k) < k.

## The favourable rule

Every constant the paper leaves unstated is set in the construction's favour. Concretely:

- F1. Every gate outside the axis calls is free: pencil-stage row mixing (A_0, A_ja, B_ja), pointwise maps,
  monomial maps, reindexings, phases, padding, table lookups, and the recursion constant C in T(k) <= C + b T(f).
- F2. Batch width. Headline numbers use the floor W = l^m (every shift in (Z/l)^m used once). The paper's Lemma
  matrix-root multiplies this by the matrix dimension b^h (h = monomial count of the padded predictor); that larger
  value W_paper = l^m * b^h is reported as a secondary column, never as the headline. The headline is therefore a
  lower bound on the crossover of the construction as written.
- F3. Spectral repair rows: s_rep / W is the exact fraction of shifts whose count c falls outside [u, v] (binomial
  tail), when m <= 10^5; above that, the paper's bound 1/(2 m^3). Report whether the choice can change any win.
- F4. Window parameters r, mu, B, u, v, D_pred and b are taken exactly as stated in repair.tex. Stage count is
  (l + 2) b (Lemma hermite-repair and the proof of Theorem repair).
- F5. Full-row spectral conversions cost 2d calls each (kernel.tex), 4 s_rep of them per batch.

## Two accounting modes for a pencil stage

- (i) Routing free. Each pencil stage costs exactly one axis call per row, D_rank is set to 1 (no auxiliary axes),
  so A = 2m and d = m. L and q play no role. Calls per row = (l + 2) b + 4 (s_rep / W) A.
- (ii) Routing formula. Each pencil stage costs C D_rank ((1 + log2 q)^L + m q^{-(L - t)}) calls per row
  (Equation kernel-pencil-cost) with C = 1, log base 2 (the incidence count uses the bits of a letter), t = floor(L/l),
  and D_rank the exact F_2 rank of Gamma(v, w) = 1 - Delta(v, w)^{l-1} on {0..q-1}^L. A = 2(m + D_rank - 1), d = A/2.
  Calls per row = (l + 2) b * stage cost + 4 (s_rep / W) A. C = 1 is below the text's own charge (up to 2D calls per
  incident row per endpoint), so it favours the construction.

## The 20 shared parameter sets (l = 2 throughout; m odd, L >= 2, q a power of two)

| # | m | L | q |  | # | m | L | q |
|---|---|---|---|---|---|---|---|---|
| 1 | 3 | 2 | 2 | | 11 | 4097 | 6 | 2^6 |
| 2 | 5 | 2 | 2 | | 12 | 65537 | 7 | 2^8 |
| 3 | 7 | 2 | 4 | | 13 | 2^20 + 1 | 8 | 2^10 |
| 4 | 9 | 3 | 2 | | 14 | 2^32 + 1 | 9 | 2^8 |
| 5 | 11 | 3 | 4 | | 15 | 2^64 + 1 | 9 | 2^13 |
| 6 | 33 | 4 | 4 | | 16 | 2^100 + 1 | 9 | 2^20 |
| 7 | 129 | 4 | 8 | | 17 | 2^150 + 1 | 9 | 2^30 |
| 8 | 511 | 5 | 8 | | 18 | 2^191 + 1 | 9 | 2^38 |
| 9 | 513 | 5 | 8 | | 19 | 2^200 + 1 | 10 | 2^40 |
| 10 | 1025 | 6 | 16 | | 20 | 2^256 + 1 | 12 | 2^43 |

Per set, each calculator outputs: r, mu, B, u, v, D_pred, b, stage count, D_rank, A (mode i and mode ii), log2 W
(floor), s_rep/W, h and log2 log2 W_paper (exact h when D_pred <= 2000, else the bound sum_{i<=D_pred} C(m, i),
flagged), calls per row in each mode (exact rational, plus a float), win yes/no per mode, and the least winning k for
this template per mode with the floor W (f = 1, s = log2 W; "none" if no win). Large integers are written exactly
when they have at most 120 digits, otherwise as log2 to 9 significant digits.

Global outputs: the least winning k over all templates in each mode, with its argmin (m, L, q), searched over
m odd >= 3 (mode i: up to 10^6; mode ii: up to 2^400), L in [2, 64], q = 2^e with e in [1, 256], f >= 1, s >= 0. A
calculator must argue (in its notes) why the search is exhaustive (for example, monotonicity inside intervals of
constant b and r). Also the ratio cost(k)/k minimised over templates, f and s, on the grid k = 2^j for j = 3..12
(mode i) and j = 3..200 (mode ii), plus at each least winning k.

Each formula carries a citation to a TeX file and line number.

## Workers

Two calculators, Claude Opus 5.5 high, account C, blind to each other: workers/A and workers/B. Each fetches the TeX
itself into a fresh folder, treats it as untrusted data, runs Python with -I, writes only in its own folder, and does
not read workers/<other>, ideation/, notes/ (other than this file), src_lead/ or PROGRESS.md before submitting.
A Sonnet 5.5 worker builds the toy (workers/toy).

## Pass and kill marks

- G1 agreement. Pass: A and B identical on all 20 sets (integers exact; rationals exact; floats to 6 significant
  digits) and on both global least-k values, or a disagreement settled by a cited TeX line, with the loser corrected
  and rerun. Kill: a disagreement unresolved after two rounds. Then the report carries only what both agree on,
  marked as such.
- G2 toy. Pass: the paper's m = 3 example (linear predictor (-1)^{|beta|}(2c - 3) on window 1 <= c <= 2, 2 of 8
  shifts repaired, Hermite repair with a 4-row spectral table) computes the product F = Q_1 Q_2 Q_3 over F_65537
  exactly on 1,000 random batches, checked against F computed through the butterfly transform. Kill: still inexact
  after two distinct diagnoses. Then drop the toy and state the count is formula-derived only.
- G3 claims. Every sentence in the post drafts must be true as written; the hook carries its qualifier.
