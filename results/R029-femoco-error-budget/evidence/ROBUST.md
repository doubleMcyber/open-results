# P7B step 4: Li robustness of P6's margin (|eps_corr| <= 0.14092 mHa), 2026-11-27 00:20 PST

P6's Li verdict: walk-operator eps_corr +0.1104 mHa (tight +0.1104, 1e guess +0.1097) against the D1 limit 0.14092
at sigma_PEA 1.2 mHa, margin 0.0305 mHa. All values are CCSD(T) correlation-energy differences E_corr(K) - E_corr(H)
on the full Li active space, (74,39) sector, ROHF -> UCCSD(T), the deposit's settings (notes/p6_calc/ccsdt_check.py).

Runs (notes/p7b_calc/run_robust.sh, Mac, OMP 4, nice 10, 23:4x to 00:20 PST; outputs notes/p7b_calc/runs/*.json and
.log; frozen-core option in notes/p7b_calc/ccsdt_check_fc.py, else identical to P6's script):

| Variant | Operator | eps_corr mHa | <= 0.14092? | Notes |
|---|---|---:|---|---|
| P6 full space (reference) | walk | +0.1104 | yes | work/p6_data/runs/li_walk.json |
| P6 full space | plain (= deposit operator, deposit 0.1362) | +0.1379 | yes | li_tight.json |
| full space, CCSD only (no (T)), from the same runs | walk | +0.6155 | no | (T) part -0.5051 |
| full space, CCSD only | plain | +0.7539 | no | (T) part -0.6160 |
| freeze the 10 lowest active orbitals | walk | -0.6055 | no | li_walk_fc10.json |
| freeze 20 | walk | -0.5308 | no | li_walk_fc20.json |
| freeze 10 | plain (B's operator) | +0.8195 | no | li_plain_fc10.json |
| (58,55) sector, full space | walk | +15.5 | n/a | CCSD NOT converged in either run (max_cycle 400); discarded |

Reading. The full-space value is a near cancellation: +0.62 mHa from CCSD and -0.51 mHa from (T). Changing the
correlation window by freezing 10 of 76 orbitals moves the walk value by 0.72 mHa and flips its sign. The proxy's
sensitivity to its own definition is about 20 times P6's margin. This hits B equally: under the frozen-10 variant
B's own operator gives 0.82 mHa. That is above Low's fit-selection threshold eps_th = 0.3 mHa, and D1 at sigma_PEA
1.0 then gives sqrt(1 + 0.83^2) + 0.82 = 2.12 > 1.6 mHa, so B would fail its own rule as well.

Verdict. P6's Li result stands under B's exact measure (full active space, the deposit's SCF and CC settings),
which is how it was stated, and no run here contradicts that measure. It is NOT robust to reasonable variants of
the proxy. The margin (0.03 mHa) is far below the proxy's definitional spread (about 0.7 mHa). Any claim built on
L2 (sigma_PEA 1.2) must say "under the baseline's CCSD(T) proxy as defined by the deposit" and carry this table.
A claim at sigma_PEA 1.0 mHa with eps_corr inside eps_th has the same dependence on the proxy as B itself and no
extra fragility. Route A's preferred version (B's call count at 1.0 mHa, DeepMind-style energy statement against
the factorized Hamiltonian) does not use the margin at all.
Not done: a different CC code or reference (Codex reproduced the full-space value in P6), DMRG-level checks.

## Addendum 01:05 PST: Reiher plain operator (route B stack rests on |eps_corr| <= 0.3004 at sigma_PEA 1.0)

notes/p7b_calc/run_robust_reiher.sh, (27,27) RHF -> RCCSD(T), tight, reiher_plain_fc{5,10,20}.json:

| Variant | plain eps_corr mHa | "normal" eps_corr mHa |
|---|---:|---:|
| full space (P6, reiher_tight.json) | -0.0135 (Low Table V 0.1254, deposit pickle 0.0136) | -0.7214 |
| freeze 5 | +1.5306 | +0.6527 |
| freeze 10 | +3.0831 | +0.9405 |
| freeze 20 | +16.7419 | +20.6669 |

At Reiher the frozen-orbital variants move the proxy by 1.5 to 17 mHa, far more than at Li. The SCF orbitals of H
and K differ (the plain operator's SCF energy is 0.227 Ha higher), so freezing each calculation's own lowest
orbitals compares different correlated spaces. The frozen variants therefore measure the window split as much as
the factorization error, and they are not the baseline's measure. What they show is that the correlation-energy
difference is a convention: B, P6 and every route B row hold only under the deposit's full-space definition.
Every claim must carry that premise. No check here falsifies a claim under that definition.
