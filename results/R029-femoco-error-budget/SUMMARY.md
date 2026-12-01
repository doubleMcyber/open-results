The QC14 P6 result is an error-budget re-split of Fu and Shang's existing circuit. It keeps the same DFTHC+BLISS fit, bits and per-call Toffoli cost. Its smallest checked margin is about 3 microhartree under the baseline's full-space CCSD(T) correlation-energy proxy. The Li result does not survive frozen-orbital variants of that proxy. The spec is ours, not DeepMind's; no human expert or Fu and Shang has reviewed this result.

At Li's FeMoco parameters, the count is 57,143 × 13,129 = 750,230,447 Toffolis, against 900,281,788 for Fu and Shang's Table IV accounting ([arXiv:2610.37847](https://arxiv.org/abs/2610.37847)). The baseline/result ratio is 1.2000, or 16.67% fewer Toffolis. The change gives phase estimation 1.2 mHa instead of 1.0 mHa within the same 1.6 mHa total error budget, using the measured factorization proxy instead of the fit-selection allowance. It is conditional accounting, with no circuit change.

Lean proves the spectrum-amplified eigenphase relation, conditional decoder resolution and error composition, and the pinned call-count arithmetic. It does not prove the per-call cost, the empirical proxy, or that this proxy bounds the true energy error. The comparator accepted the eight frozen statements with standard axioms in sandboxed Linux job 2028834; a proof replaced by `sorry` and a changed numerical bound were rejected.

Reiher does not go below its comparison count. Its measured walk error would require at least 45,913 calls and 419,782,559 Toffolis before decoder curvature, above 285,663,420. That comparison uses a different published fit, which P6 did not test.

Status: Settled, unreviewed (comparator check against our own conditional statements; sandboxed positive and negative controls; empirical premises remain; no human expert review; not reviewed by Fu and Shang or Google DeepMind).

[RESULT.md](RESULT.md) gives the statements, margins and limitations. [VERIFY.md](VERIFY.md) records commands, verdicts and hashes. [lean/](lean/) contains the archived proofs; [evidence/](evidence/) contains the numerical records. No Lean or chemistry calculation was rerun for this entry.
