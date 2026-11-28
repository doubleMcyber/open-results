# QC29 PREREG amendment v2 (lead 1, 2026-11-27 18:13 PST, after round 1; v1 results preserved)

Round 1 (PREREG.md, v1) is complete and its results stand as recorded: workers/A/results.json and
workers/B/results.json agree on all 20 sets in every column except log2log2_W_paper, and on both global values
(mode i: k = 1539 at m = 513; mode ii: k = 3678112681945490815392964531846932031265069, about 2^141.40, at
m = 1226037560648496938464321510615643384072301, L = 7, q = 2^27).

Why an amendment. Worker A cited repair.tex line 199: if s = 0, P already gives F (one predictor application, b
stages). With the favourable exact tail (F3), s_rep = 0 for every m <= 69. Under v1 mode (i) (one call per pencil
stage) this gives a "win" at m = 17, k = 51. That win is an artifact: at s = 0 the predictor equals F, and the v1
convention charges a pencil stage less than one query costs in the paper's own count (a common kernel costs 2D calls
per row, D one-axis calls on each half, kernel.tex lines 195-200). The v1 mode (i) convention is therefore not a
valid floor. v1 numbers are kept for the record and are not compared with v2 numbers as the same measurement.

Changes (everything else in PREREG.md stands):
- V2-1. Mode (i) routing free: each pencil stage costs 2 D calls per row with D = 1, that is 2 calls (perfect sharing:
  a stage with all m queries costs what one query's endpoint transforms cost). A = 2m, d = m as before.
- V2-2. Both modes: the stage count is b when s_rep = 0 (repair.tex line 199) and (l + 2) b otherwise. Conversions
  are charged only when s_rep > 0.
- V2-3. log2log2_W_paper means log2(log2(W_paper)) with W_paper = 2^m b^h (one logarithm each, no more).
- V2-4. Also report, for the mode (ii) argmin, log2 k when the batch counts the q^L labels (W = 2^m q^L), as a
  secondary value.
Pass and kill marks: as in PREREG.md G1, applied to the v2 values.
