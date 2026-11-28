# QC29 PREREG v3: viability routes (lead 2, 2026-11-27 20:10 PST, committed before any count of record)

Scope. Owner question (11-27 19:31): does lead 1's result make the theorem unviable for everything in use today, and
are there cheaper constructions or settings where it is useful? Routes and ranking come from
ideation/MERGE_VIABLE.md. PREREG.md and PREREG_v2.md stand for lead 1's measurement. v3 numbers are a new
measurement and are not compared with v1 or v2 numbers as the same quantity, except the stated control.

Disclosure. Before writing this file the lead ran a float scoping scan (lead2/scope.py, symmetric windows only,
not of record). It suggested a favourable-model crossover near k = 38 (external batch) or k = 57 (single array) for
the 2-application Horner variant. It informed the design of R1 below; it is not a result.

Lane pass (brief unit 4): a concrete setting with real users where a variant of the construction uses fewer
operations than the best published method at some N <= 2^40, under that setting's cost model, confirmed by two blind
calculators that agree and a runnable exact check at a small size. Lane kill: every route below killed, or
2026-11-30 19:31 PST.

Baselines used across routes (citations checked by the lead on 11-27 through a web fetch; claims are the sources'
own and unrefereed unless marked):
- Butterfly: k 2^k two-input gates for the 2^k-point WHT.
- Sussman, github.com/jacobalansussman/wht-fewer-operations (repository, self-reported): weighted lines au + bv
  with doublings free, (3/4) N log2 N + N/4 on N = 2^k, 304 at N = 64; with every add, subtract or constant
  multiply counted, (5/6) N log2 N + N on N = 8^j, 384 at N = 64. It cites Alman and Rao (2023) at 23/24 N log2 N
  (not confirmed by the lead: the PDF did not parse).
- Morgenstern: at least (1/2) N log2 N gates for bounded coefficients (|a|, |b| <= 1), as cited by Sussman.

## R1. Lean construction for the batched exact WHT

Setting and users. Exact Walsh-Hadamard transforms at N = 2^k, k <= 40, often in batches: randomized Hadamard
sketches (SRHT, Fastfood), Hadamard rotations in quantized LLM inference, exact XOR convolution modulo a prime,
Reed-Muller decoding. Cost they pay: every addition, subtraction and scaling (plus memory passes, not counted here).
Best published baseline: Sussman (3/4) k + 1/4 gates per entry (self-reported); butterfly k per entry.

Variants (all at radix 2, one recursion level, f = 1 unless stated):
- rho, predictor applications in the repair: 4 (paper, Hermite g, l + 2), 3 (Hermite with linearity:
  g(P)X - PZ + FZ = (3/2)PX - P(P^2 X/2 + Z) + FZ), 2 (field only: Z with hat Z_i = hat X_i on J, recovered as
  e_i/(p_i - z) where p_i != z; output PX - PZ + FZ).
- Predictor: P1 the paper's (b pencil stages, b the least power of 2 >= max(2, D)); P2 univariate Horner in
  C_beta = (m - sum_j s_j Q_j)/2, s_j = (-1)^beta_j, D stages, D = v - u.
- Window: Wp the paper's Hoeffding [u, v]; Wf any 0 <= u <= v <= m chosen to minimise calls, exact binomial tail.
- Batch: Bi internal, s = m inactive bits, all 2^m shifts, k = 3m; Be external, the user supplies 2^m independent
  transforms, k = 2m per transform.

Track (a), favourable count (lead 1's v2 mode (i) rules extended). Calls per row = 2 rho S + 4 t A, with S the
predictor stage count, A = 2m, t = (rows outside [u, v])/2^m exactly. If [u, v] = [0, m], one application, 2 S
calls, no conversions. Cost per entry: (calls + s)/(A + s) relative to the butterfly. Gates outside calls free.
Outputs per variant (24 combinations): least k with ratio < 1, argmin m, u, v, D, t as an exact fraction, calls as
an exact rational; and least k with cost per entry below Sussman's (3/4) k + 1/4 (both sides per entry, calls
counted as 1 gate per entry each at f = 1). For Be with rho = 2, 3 and P2, Wf, the stage budget
beta(k) = max over windows of (A - 4 t A)/(rho S), the largest cost per stage in calls (gates per entry at f = 1)
that still beats the butterfly, at k = 16, 20, ..., 40, and the same against Sussman.
Control: rho = 4, P1, Wp, Bi must reproduce lead 1's v2 mode (i) value k = 6147 at m = 2049.

Track (b), realisable stage. Cost in gates per entry, all gates counted, of one pencil stage
sum_j a_j Q_j (row-diagonal a_j) at m = 8 to 20, f = 1: (b1) per query, each Q_j through its own endpoint
transforms; (b2) direct form Q_j = (1/2)(I + X_a + X_b - X_a X_b), X_a the bit flip on axis a, with the best
common-subexpression elimination the worker can run (greedy, Paar style) at m = 2, 3, 4 and an explicit
extrapolation rule; (b3) the paper's free-rectangle sharing at its smallest labels, counting the sum over queries
at the destination. Also any cheaper realisable stage the worker finds.

Exact check (G2'). A toy over F_p, p = 65537 (and over Q at m = 3), runs the rho = 2 and rho = 3 repairs with
predictor P2 at m = 3, 4, 5, 6, windows including the Wf argmins, all shifts, on 1,000 random batches at m <= 4 and
100 at m = 5, 6 (seed 20261127). Target: F = prod_j Q_j applied query by query. Controls: no repair must fail; the
rho = 2 repair with the division skipped must fail.

Pass R1: track (b) gives an explicit realisable circuit whose whole count is below Sussman's at some k <= 40, the
toy passes, and two blind calculators agree on the count. Kill R1: for every k <= 40 the cheapest realisable stage
found costs more than beta(k), or track (a) has no win at k <= 40. Agreement gate for track (a) numbers: calculators
A and B agree exactly on all integer outputs and on rationals; any mismatch is diagnosed before the numbers are used.

## R2. Fixed 16- and 64-point Hadamard codelets (video SATD)

Setting and users. Video encoders score motion candidates by SATD: x264 and x265 use 4x4 (N = 16) and 8x8 (N = 64)
Hadamard transforms of residual blocks, one block at a time. Cost they pay: SIMD add/sub/abs instruction count,
proportional to add/sub count per block. Baseline: butterfly 64 adds (N = 16) and 384 (N = 64); Sussman 304
weighted gates at N = 64 (doublings free) and 384 counting every operation; Sussman's (3/4) N log2 N + N/4 gives
52 at N = 16.

Construction-style circuit: m = 2 (N = 16) or 3 (N = 64), f = 1, A = 2m one-bit axes, F = prod_j Q_j. Batch one
row (beta = 0), and also the all-shift batch (2^m rows) as a second option. Predictor P2 by Horner on C, any window;
repair computes the exceptional spectral coefficients and broadcasts the correction. Every gate counted, in both
of Sussman's models; C and the repair optimised by the best common-subexpression elimination the worker can run.

Pass R2: a construction-style circuit at N = 16 or 64 with fewer gates than the best published count in the same
model, checked on all N basis vectors (exact rationals), confirmed by a second blind count. Kill R2: every window
and both batch options give at least the butterfly count in the model used, or at least Sussman's count where he
gives one.

## R3. CKKS homomorphic DFT (CoeffToSlot)

Setting and users. CKKS bootstrapping in FHE libraries (Lattigo, OpenFHE, HEaaN), 2^12 to 2^16 slots. Cost they pay:
key switches (rotations, after hoisting) and multiplicative levels consumed. Baseline: the factored DFT with
baby-step giant-step and level collapsing, 3 to 4 levels (Han and Ki 2020; Bossuat, Mouchet, Troncoso-Pastoriza and
Hubaux 2021; citations from the ideation, the worker must verify the published rotation and level counts).

Test: derive, for the construction applied to the slot DFT (its own count, including the cyclic packing of
packing.tex where it applies), the levels and key switches of the predictor stages and the repair conversions at
16 slots symbolically and at 2^12 to 2^16 by formula. Pass R3: fewer key switches at no more levels, or fewer levels
at no more key switches, than the verified baseline at some slot count, with an exact symbolic check at 16 slots and
a second blind derivation. Kill R3: at every slot count, levels exceed the baseline's and key switches are not fewer.

## R4. Predictor without repair (approximate or certified WHT)

Setting and users. Hadamard rotations before quantization in LLM inference (QuaRot, HadaCore), sketching. Cost they
pay: kernel time, roughly adds and memory passes; for sketches, accuracy per cost. Baseline: butterfly on GPU
(HadaCore, author-reported); for sketching, any fast JL transform with the same embedding guarantee.
Test: (i) cost of the predictor alone, rho = 1, using R1 track (b)'s stage cost, at widths 2^12 to 2^15;
(ii) relative L2 error of the predictor alone at m = 6 on Gaussian inputs and on an input concentrated on one
off-window frequency. Pass R4: predictor alone costs fewer gates than the butterfly at some width and its error
meets a stated certificate on both inputs. Kill R4: the predictor alone costs at least the butterfly at every width
2^12 to 2^15, or the concentrated input breaks the certificate.

## R5. Prime-field NTTs in ZK provers (Goldilocks, BabyBear)

Setting and users. Plonky3, ICICLE and similar provers, N = 2^20 to 2^30. Cost they pay: field multiplications
(additions and shifts cheaper), memory passes. Baseline: radix-2 NTT, (N/2) log2 N multiplications; Goldilocks
radix-64 with twiddles of the form 2^(3j) as shifts (Ingonyama, citation to verify).
Test: count field multiplications per entry for the construction's cyclic route (packing.tex: 8n <= erN <= 9n, plus
its prime-axis grid) and for any lean variant, against the baseline at 2^20 to 2^30. Pass R5: fewer multiplications
per entry at some N <= 2^30 with additions within 2 times the baseline, exact check at small size, two blind counts.
Kill R5: the multiplication count exceeds the baseline's at every N in range.

## R6. Remaining settings (one combined sheet)

Items: distributed 3D FFT (bytes across one network cut against one all-to-all, Koopman and Bisseling FFTU);
GF(2)[x] products in BIKE, HQC and Binius (bit operations against additive FFT, Chen et al. 2018, and Harvey and
van der Hoeven); parity of shared secret bits in MPC and FHE (share multiplications against Catrina and de Hoogh's
mod-2); the swap corollary for disk or tape transposes (passes against 2 to 3 passes). Each item gets its cost
model, a verified baseline count, the construction's count, and pass or kill by the same rule: pass needs fewer
operations than the baseline at some N <= 2^40 with an exact small check and two blind counts; kill otherwise.

## Gates and workers

Workers: Claude only (Codex is ideation only). Opus 5.5 high for derivations, Sonnet 5.5 for scripts, at most three
at once, Mac gates before each launch. Any claimed win (lane pass) needs two blind calculators that agree and the
exact check. A kill needs one count the lead has rerun or checked by hand.
