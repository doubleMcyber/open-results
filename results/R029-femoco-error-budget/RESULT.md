# R029: FeMoco Toffoli total under a re-split error budget

The P6 result assigns more of the existing chemical-accuracy budget to phase estimation while retaining Fu and Shang's DFTHC+BLISS fit, bit widths and walk circuit. At Li's parameters it gives 750,230,447 Toffolis. This is conditional on the baseline's empirical error model. The smallest accepted margin is about 3 microhartree, and frozen-orbital variants fail. No human expert or Fu and Shang has reviewed the result.

## What the proof establishes

The frozen file is `notes/frozen_p6/SpectrumAmp_frozen.lean` at `2fee8d8`; proofs are `lean/THC/Core/SpectrumAmp.lean` at `e1727d1`. The namespace is `QC14.CoreSA`. Publication copies and their original hashes are in [lean/](lean/) and [lean/SOURCES.json](lean/SOURCES.json). There are eight frozen theorems, plus two compared definitions:

```lean
noncomputable def lamEff (Λ g : ℝ) : ℝ := Real.sqrt (g * (2 * Λ - g))
noncomputable def saCalls (Λ g σ : ℝ) : ℕ := qpeWalkSteps (lamEff Λ g) σ
```

`qpeWalkSteps` is the ceiling `⌈π λ_eff / (2 σ)⌉`. For a square-root block encoding with `b² = E − L` and `α² = 2Λ`, the squared walk has phase `± arccos((E − L)/Λ − 1)`. The decoder is `L + Λ(1 + cos φ)`. Given a phase estimate within `π/(2S)`, the decoder error is at most `σ + Λσ²/(2λ_eff²)` over the stated spectral window. A sector-agreement premise adds `εK` to this bound.

These are conditional mathematical statements. The empirical CCSD(T) correlation-energy difference does not establish the operator-sector agreement premise. The eight theorems do not supply an SOS dilation, prove Fu and Shang's per-call cost, or prove the RMS error or success probability of a concrete phase-estimation program. The Lean Hermitian-dilation walk and the costed rectangular walk share the eigenphase relation; their circuit-cost identification is not proved here. The statement reader checked the call unit against Low et al.'s walk-query convention.

The exact frozen theorem declarations follow. Proof bodies are in the solution file; `open` declarations and implicit size variables are as in the frozen file.

```lean
theorem sa_walk_sq_eigen {α Λ L E b : ℝ} {B : Operator (2 ^ k)} {U : Unitary (2 ^ (k + m))}
    (hU : IsQubitizedBlockEncodingUnitary α B U) (x : Fin (2 ^ (k + m)) → ℂ)
    (hPx : walkAuxZeroProjector k m *ᵥ x = x) (hBx : sysEmbed k m B *ᵥ x = (b : ℂ) • x)
    (hx : x ≠ 0) (hlt : |b / α| < 1) (hΛ : 0 < Λ) (hα2 : α ^ 2 = 2 * Λ) (hb2 : b ^ 2 = E - L) :
    ∃ (v : Fin (2 ^ (k + m)) → ℂ) (s : ℝ), (s = 1 ∨ s = -1) ∧ v ≠ 0 ∧
      ((walkOperator U).1 * (walkOperator U).1) *ᵥ v =
        Complex.exp (((s * Real.arccos ((E - L) / Λ - 1) : ℝ) : ℂ) * Complex.I) • v
```

```lean
theorem sa_energy_error {Λ g σ L E φest s : ℝ} (hσ : 0 < σ) (hEL : 0 < E - L) (hg : E - L ≤ g)
    (hgΛ : g ≤ Λ) (hs : s = 1 ∨ s = -1)
    (h : |φest - s * Real.arccos ((E - L) / Λ - 1)| ≤ π / (2 * (saCalls Λ g σ : ℝ))) :
    |(L + Λ * (1 + Real.cos φest)) - E| ≤ σ + Λ * σ ^ 2 / (2 * lamEff Λ g ^ 2)
```

```lean
theorem sa_energy_budget {N η : ℕ} {K Htrue : Operator (2 ^ (2 * N))} {εK Λ g σ L E φest s : ℝ}
    (hH : Htrue.IsHermitian) (hAgree : AgreesOnElectronSector N η Htrue K εK)
    {ψ : Fin (2 ^ (2 * N)) → ℂ} (hψ : ψ ≠ 0)
    (hPψ : electronSectorProjector (2 * N) η *ᵥ ψ = ψ) (hKψ : K *ᵥ ψ = (E : ℂ) • ψ)
    (hσ : 0 < σ) (hEL : 0 < E - L) (hg : E - L ≤ g) (hgΛ : g ≤ Λ) (hs : s = 1 ∨ s = -1)
    (h : |φest - s * Real.arccos ((E - L) / Λ - 1)| ≤ π / (2 * (saCalls Λ g σ : ℝ))) :
    ∃ (φ : Fin (2 ^ (2 * N)) → ℂ) (E' : ℝ), φ ≠ 0 ∧
      electronSectorProjector (2 * N) η *ᵥ φ = φ ∧ Htrue *ᵥ φ = (E' : ℂ) • φ ∧
      |(L + Λ * (1 + Real.cos φest)) - E'| ≤ σ + Λ * σ ^ 2 / (2 * lamEff Λ g ^ 2) + εK
```

```lean
theorem li_calls_baseline : saCalls 179.72964 5.382034968 0.001 = 68572
```

```lean
theorem reiher_calls_baseline : saCalls 58.344006 4.05352563 0.001 = 33564
```

```lean
theorem li_calls_below : saCalls 179.72964 5.382034968 0.0012 = 57143 ∧
    saCalls 179.72964 5.382034968 0.0012 * 13129 = 750230447 ∧ 750230447 < 900281788
```

```lean
theorem reiher_calls_below : saCalls 58.344006 4.05352563 0.0012 = 27970 ∧
    saCalls 58.344006 4.05352563 0.0012 * 9143 = 255729710 ∧ 255729710 < 285663420
```

```lean
theorem second_order_small :
    (5.382034968 : ℝ) ≤ 179.72964 ∧ (4.05352563 : ℝ) ≤ 58.344006 ∧
    (179.72964 : ℝ) * 0.0012 ^ 2 / (2 * lamEff 179.72964 5.382034968 ^ 2) < 1e-7 ∧
    (58.344006 : ℝ) * 0.0012 ^ 2 / (2 * lamEff 58.344006 4.05352563 ^ 2) < 1e-7
```

`reiher_calls_below` is true arithmetic at its stipulated inputs. It is not a successful Reiher accuracy result: the subsequent walk-operator measurement failed the required error budget. The frozen comments retain that earlier candidate for the historical record.

## Counts and their sources

| Quantity | Value | Source |
|---|---:|---|
| Li active space | 76 orbitals, 113 electrons | Frozen `li_calls_baseline` comment; Fu and Shang Table IV |
| Li `Λ`, HF-adjusted `g` (Ha) | 179.72964, 5.382034968 | Frozen numeric theorems; deposit `final_rbc_systems.csv`, columns “Spectral norm above zero” and “Adjusted SOS Gap” |
| Li coefficient, rotation bits | 9, 15 | Fu and Shang Table IV |
| Li per-call Toffolis | 13,129 | Fu and Shang Table IV; stipulated constant in `li_calls_below`, not a proved gate count |
| Li calls at 1.0 mHa | 68,572 | `li_calls_baseline` |
| Li calls at 1.2 mHa | 57,143 | `li_calls_below` |
| Li baseline total | 900,281,788 | 68,572 × 13,129; `li_calls_below` comparison constant |
| Li re-split total | 750,230,447 | `li_calls_below` |
| Baseline/result; result/baseline | 1.200006999983; 0.833328472263 | [Scalar recheck](evidence/arithmetic-recheck.txt), from the preceding totals |
| Saving | 150,051,341 Toffolis, 16.667152774% | Same scalar recheck |
| Reiher candidate `Λ`, `g` (Ha) | 58.344006, 4.05352563 | Frozen numeric theorems, same deposit columns |
| Reiher candidate calls, cost, total at 1.2 mHa | 27,970; 9,143; 255,729,710 | `reiher_calls_below`, accuracy premise fails |
| Reiher comparison total | 285,663,420 = 24,066 × 11,870 | Fu and Shang Table V accounting, recorded in [original arithmetic](evidence/arithmetic-original.txt) |

Fu and Shang's [Table IV, page 9](https://arxiv.org/pdf/2610.37847) prints the Li total rounded as `0.90 × 10^9`. The exact 900,281,788 is the reconstruction above, not a nine-digit number printed in that table. Their Table V uses a different Reiher fit at 1.4 mHa. The candidate Reiher count here uses the Table IV fit and is not evidence against that other fit.

The source deposit is [Zenodo 17066718](https://doi.org/10.5281/zenodo.17066718). The CSV and factor arrays are not bundled. The frozen literals fix the numerical inputs to Lean. The original calculation reports also distinguish HF-adjusted gaps from CCSD(T)-adjusted gaps; the proof uses the former. A valid slack bound for the implemented operator remains a premise.

## Error-budget equation and margins

The governing rule is Low et al.'s Eq. D1, with energies in mHa:

```text
sqrt(sigma_PEA^2 + sigma_trunc^2) + |eps_corr| + |mean eps_trunc| <= 1.6.
```

The re-split keeps `sigma_trunc = 0.830` and assumes `mean eps_trunc = 0`, as in the baseline. It changes `sigma_PEA` from `1.0` to `1.2`, using the measured `|eps_corr|` instead of reserving the full fit-selection threshold `0.3`. These choices are recorded in `notes/SPEC_10X.md`, second amendment at `4bf1e18`, and the final result note at `50eefc0`. They supersede the initial linear `1.2 + 0.35 + 0.05` proposal at `dd3fbbd`. That initial proposal did not accommodate the rounding error at the existing bits and is not the final claim. [Low et al., Appendix D](https://arxiv.org/pdf/2502.15882v1) describes the rounding assumptions.

At 1.2 mHa the available residual is `1.6 − sqrt(1.2² + 0.830²) = 0.140924950525 mHa`. The recorded conservative cutoff is `0.14092 mHa`. The table gives margins before charging decoder curvature. Each JSON source below is a path-sanitized copy of `notes/p6_calc/runs/<name>` at `50eefc0`.

| Li measure | Signed error (mHa) | Residual margin at 1.2 mHa (mHa) | Source |
|---|---:|---:|---|
| Fit-selection allowance | +0.300000000 | −0.159075049 | `SPEC_10X.md` at `4bf1e18` |
| Published fit | +0.136200000 | +0.004724951 | Low et al. Table V; [original arithmetic](evidence/arithmetic-original.txt) |
| Deposit pickle value | +0.134259849 | +0.006665102 | [li_h.json](evidence/runs/li_h.json), `1000 * stored_diff[3]` |
| Plain, default | +0.137865408 | +0.003059542 | [li_h.json](evidence/runs/li_h.json), `K_plain.delta_corr_mHa` |
| Plain, tight | +0.137874758 | +0.003050193 | [li_tight.json](evidence/runs/li_tight.json), same key |
| Walk, default | +0.110410008 | +0.030514943 | [li_walk.json](evidence/runs/li_walk.json), `K_walk.delta_corr_mHa` |
| Walk, tight | +0.110419294 | +0.030505656 | [li_walk_tight.json](evidence/runs/li_walk_tight.json), same key |
| Walk, one-electron guess | +0.109689914 | +0.031235037 | [li_walk_1e.json](evidence/runs/li_walk_1e.json), same key |

The Li curvature term is `0.000067905925 mHa`; deducting it leaves `0.002982287 mHa`, about 3 microhartree, on the tight plain check. The curvature at Reiher is `0.000092007755 mHa`. Both are below `0.0001 mHa`, proved by `second_order_small`. The [recheck script](evidence/check_numbers.py) regenerates [margins.csv](evidence/margins.csv) from the archived JSON and independently recomputes the ceilings and curvature using scalar arithmetic.

## What the CCSD(T) check measures

The measured quantity is `E_corr(K) − E_corr(H)`, with `E_corr = E_CCSD(T) − E_SCF`. It is a correlation-energy proxy, not an operator-norm bound or a certified total-energy error. The [archived check script](evidence/ccsdt_check.py), from `50eefc0`, defines three operators: plain, normal and walk. After undoing the common symmetry shift, the walk uses the fitted two-body tensor and the one-body integral `Hcore + J[D] − K[D]/2`, where `D` is the exact minus fitted two-body tensor. The final result note in `SPEC_10X.md` resolves this choice using the deposit's walk-construction code and Low et al.'s exact-contraction replacement. The plain operator retains `Hcore`; it is the baseline's reported proxy check and is retained conservatively alongside the walk check.

The Li runs use the full active space in the deposit-matching `(nalpha, nbeta) = (74,39)` sector, ROHF converted to UHF for UCCSD(T). Reiher uses `(27,27)`, RHF and RCCSD(T). The script uses PySCF; the P6 handoff records version 2.8.0. Default CC tolerances are `1e-7` and `5e-6`, tight tolerances `1e-9` and `1e-7`, with `max_cycle = 400`. Every archived P6 SCF and CC result reports convergence. The script and [JSON records](evidence/runs/) contain the individual SCF, CCSD and triples energies.

A separate Codex report gives Li walk errors `+0.111524` default, `+0.111537` tight and `+0.110549 mHa` with a one-electron guess. These are close, but not identical, to the lead's values and all pass D1. The [independent-report excerpt](evidence/li-independent.txt) is the available source; its underlying Li JSON was not available in the named worker directory when this entry was assembled. This was a second implementation on the same machine, not an independent-machine or independent-method validation. The report notes a spin-sector caveat: `(74,39)` has `2M_S = 35`, whereas the FCIDUMP header says `MS2 = 3`. No test of that header sector or identification with a physical ground state is claimed.

The normal variant is a different one-body operator and gives Li `+0.852541695` default and `+0.852604954 mHa` tight, outside the budget ([li_h.json](evidence/runs/li_h.json), [li_tight.json](evidence/runs/li_tight.json)). It is not the final walk operator and cannot be silently substituted for it.

At Reiher, the lead's tight walk check is `−0.493958266 mHa` ([reiher_walk.json](evidence/runs/reiher_walk.json)). Even before decoder curvature this caps phase-estimation error at `0.731046043183 mHa`, requiring at least 45,913 calls × 9,143 = 419,782,559 Toffolis ([scalar recheck](evidence/arithmetic-recheck.txt)). That exceeds 285,663,420. Low's Table V Reiher proxy `+0.1254 mHa` differs from the deposit's `−0.013599979 mHa` and the tight plain reproduction `−0.013475008 mHa` ([reiher_tight.json](evidence/runs/reiher_tight.json)); the table/pickle discrepancy is unresolved. Fu and Shang's better Reiher comparison uses the other `(24,40,13)` fit, which was not measured in P6. No claim against its accuracy is made.

## Robustness limitation

The later P7B note [ROBUST.md](evidence/ROBUST.md) reports the following Li variants, all in mHa. Its values are rounded as recorded in that note; the full-space P6 rows above provide the more precise inputs.

| Variant | Walk error | Plain error | Passes `|eps_corr| <= 0.14092`? |
|---|---:|---:|---|
| Full-space CCSD(T) | +0.1104 | +0.1379 | yes |
| Full-space CCSD without triples | +0.6155 | +0.7539 | no |
| Freeze lowest 10 active orbitals | −0.6055 | +0.8195 | no |
| Freeze lowest 20 active orbitals | −0.5308 | not reported | no for walk |

The walk's small full-space result depends on cancellation between the CCSD and triples contributions. Changing the correlation window reverses its sign and overwhelms the margin. Frozen-orbital calculations also fail for the baseline's plain operator; they are not the baseline's defined proxy. The `(58,55)` alternative-sector runs did not converge and were discarded. No different CC code, independent-machine check or DMRG-level validation is supplied.

## Relation to R025 and R028

[R025](../R025-thc-femoco-walk-step/) is the per-step THC block-encoding result for DeepMind's `THCFactorization` spec. It does not establish this re-split total. [R028](../R028-femoco-whole-program/) is the separate whole-program proof of 3,296,386,866 T gates, reported as `0.9154×` Fu and Shang after charging 4 T per Toffoli, with its own frozen rounded-Hamiltonian statement. These values and that convention come from R028's `SUMMARY.md` and `RESULT.md`. R029 counts Toffolis under a re-split empirical budget. It is not the R028 program recosted, and the two ratios cannot be combined.

Status: Settled, unreviewed (eight conditional statements accepted by the comparator against our own spec, with standard axioms; no human expert review; not reviewed by Fu and Shang or Google DeepMind). The proof and source revisions are historical; this entry adds documentation and scalar checks, not a new Lean or chemistry run. It makes no current priority claim.
