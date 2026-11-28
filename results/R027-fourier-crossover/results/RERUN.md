# Rerunning the checks

Run all commands from the entry folder. Times are single-threaded on an Apple M2 Max. The original runs used
Python 3.11.9; the reruns of 2026-11-28 recorded here used Python 3.15.2 and numpy 2.5.4.

## 1. Cheap checks

```
python3 -I verify.py
```

Standard library only, about 40 seconds. It compares calculators A and B on the published result files (both
rounds), compares the viability calculators v3A and v3B, recomputes the mode (i) crossover and the lean-variant
crossovers from its own code, checks the mode (ii) argmin and the miss at m - 2 with exact rationals, checks the
D_rank closed form, the projector stage and the kill arithmetic, recomputes the digit and atom counts, and reruns the
m = 3 exact toy. It writes `results/verify.txt`. A nonzero exit status means a check failed.

## 2. Rerunning the calculators

`src/rerun.py` copies a calculator folder to a temporary directory, runs it there with `python3 -I`, and compares
its JSON output with the published file in `data/` (timing and interpreter fields dropped; floating-point error
fields below 1e-9 count as equal, since their last digits vary with the numpy version). Published files are never
overwritten.

| Command | What it reruns | Needs | Time (2026-11-28) | Result (2026-11-28) |
|---|---|---|---|---|
| `python3 -I src/rerun.py crossovers` | round-2 calculators A and B: 20 sets, both crossovers, ratio grids | standard library | 3 to 5 min (A 167 to 231 s, B 44 to 75 s) | both files equal to `data/round2/` |
| `python3 -I src/rerun.py viability` | v3A and v3B track (a) and stage counts, v3A repair check, v3B verify, NTT counts (R5), GF(2)[x], MPC parity and transpose (R6) | standard library | about 1.5 min | all nine outputs equal to `data/v3/` |
| `python3 -I src/rerun.py viability-numpy` | G2' toy, predictor-only (R4), distributed FFT (R6), CKKS (R3), codelets (R2) | numpy | 35 min or more (the G2' toy took 543 s originally and over 13 min here; the codelets about 20 min) | not completed: the rerun was stopped during the G2' toy for lack of time. Run separately, `r4.py`, `r6_fft.py` and `fhe.py` exited 0 with output equal to `data/v3/` (fhe up to rounding errors below 1e-9). The G2' toy and codelets were not rerun; their original output is in `data/logs/v3toy_out.txt` and `data/v3/codelet*.json` |
| `python3 -I src/rerun.py round1` | round-1 calculators A and B (the v1 rule, on record only) | standard library | about 4.5 min (A 241 s, B 22 s) | both files equal to `data/round1/` |
| `python3 -I src/rerun.py toy` | the m = 3 exact toy | standard library | about 10 s | `RESULT: PASS` |

To compare two fresh result files with each other instead of the published ones:

```
python3 -I src/lead/diff_ab_v2.py path/to/A_results_v2.json path/to/B_results_v2.json    # round 2
python3 -I src/lead/diff_ab.py path/to/A_results.json path/to/B_results.json             # round 1
```

With no arguments both read `data/`. Round 2 prints `set/global mismatches: 0`. Round 1 prints 20 mismatches, all
in the column log2log2_W_paper, as recorded in `data/round1/diff_v1.txt`.

The codelet search is randomized with a fixed seed and parts of it are time-budgeted, so reruns do not match gate
for gate (the worker saw b1 [0,0] at N = 16 range from 71 to 77 over development runs). The published N = 16 counts
come from a revision of `codelet.py` made before the N = 64 effort settings, the relation filter, `resume` and `merge`
were added; the shipped file is the final revision. The published N = 64 run stopped once on a false modular relation
and was resumed (`codelet.py 64 resume`), keeping its first cases. `rerun.py` therefore checks only that the verdict
at each size is still a kill and prints the new cheapest counts.

## 3. Other scripts

```
python3 -I src/lead/check.py      # D_rank closed form against brute force; least mode (i) m under the v1 rule
python3 -I src/lead/check3.py     # D_rank exceptions for L <= 12, q <= 64 (expect none); coarse mode (ii) scan
python3 -I src/lead/physics.py    # atom counts for the Earth, the Sun and the observable universe
python3 -I src/A/checks/verify.py # calculator A's own spot checks
```

The figure needs matplotlib. `src/lead/envelope.py` writes `envelope_i.csv` and `envelope_ii.csv` to the current
folder, and `src/lead/figure.py [csv-folder]` draws `crossover.png` and `crossover.svg` into the current folder
(default input: `data/round2/`). Run both from an empty folder to avoid overwriting the published files.

## Edits to copied files

Absolute paths were replaced by paths relative to the script: the output folder of `src/A/calc.py`, the import
paths of `src/A/calc_v2.py`, `src/A/checks/verify.py`, `src/lead/check3.py` and `src/lead/envelope.py`. The two diff
scripts now take file paths as arguments and default to `data/`. `src/lead/figure.py` reads its CSV files from
`data/round2/` (or a given folder) and writes to the current folder. `src/toy/check.py` prints the SHA-256 sums of the
paper's `repair.tex` and `kernel.tex` when present and skips them otherwise, since the TeX is not shipped; the
original output with both sums is `data/logs/toy_check_output.txt`, and the sums match `paper/SHA256SUMS`. No other
line of any script was changed, and no number in any data file was edited. Result files were renamed when copied
into `data/` (for example `workers/A/results_v2.json` became `data/round2/A_results_v2.json`).
