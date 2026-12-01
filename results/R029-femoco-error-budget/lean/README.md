This is the P6 source snapshot, not the later whole-program solution in R028.

`proj/THC/Core/SpectrumAmp.lean` is the proof module at `e1727d1`.
`frozen/SpectrumAmp_frozen.lean` is the frozen statement at `2fee8d8`;
`proj/THC/Challenge/SpectrumAmp.lean` is the identical challenge copy at `e1727d1`.
The frozen/challenge copies intentionally contain `sorry`. The eight solution proofs
replace those placeholders. The 84-module local import closure is included at the
proof revision; external imports are listed in `SOURCES.json`.

Comments were sanitized for publication. No Lean code or theorem statement was changed.
The frozen docstring's Reiher total is historical arithmetic. The later empirical
walk-operator check rules out that physical claim; see ../RESULT.md. Likewise, the
original item-(c) wording predates the final D1 accounting amendment.

The two comparison definitions `lamEff` and `saCalls` are noncomputable real-valued
mathematical formulas. This entry does not provide a new executable circuit or claim
a constructive circuit-hole audit. The only numerical cost supplied to `li_calls_below`
is the existing per-call constant.

See ../VERIFY.md before reproducing. Do not run the Lean or chemistry checks on a
shared personal machine. No build was performed while assembling this directory.
