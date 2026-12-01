/-
Copyright 2026 QC14 contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import THC.Core.Walk
public import THC.Core.Energy

/-!
# P6 step 3: the spectrum-amplified walk decoder, its resolution and the call count

FROZEN STATEMENTS (lead, 2026-11-26, notes/SPEC_10X.md amendment of 2026-11-26). Workers fill the proofs only.

Spectrum amplification (Low, King et al., arXiv:2502.15882): with `H - L = A†A` on the sector, a Hermitian
operator `B` whose eigenvalues `b` satisfy `b² = E - L` is block-encoded with normalization `α`, `α² = 2Λ`. Two walk
steps `W²` then have eigenphases `φ = ± arccos((E - L)/Λ - 1)`, so the decoder is `E = L + Λ (1 + cos φ)`. Near
`E - L = g` the slope is `λ_eff = sqrt(g (2Λ - g))`, and the baseline charges `S = ⌈π λ_eff / (2 σ)⌉` calls
(`saCalls`). Below:

* `sa_walk_sq_eigen`: the `W²` eigenphase relation, from `QC14.CoreWalk.walk_eigen`.
* `sa_energy_error`: a phase estimate within `π / (2 S)` decodes to an energy within `σ + Λ σ² / (2 λ_eff²)`;
  the second term is the curvature of `cos` (about 7e-8 Ha at both FeMoco pins) and is charged to budget item (c).
  The bound holds for any eigenvalue with `0 < E - L ≤ g ≤ Λ`, so `g` may be an upper estimate of the slack.
* `sa_energy_budget`: with the implemented Hamiltonian agreeing with a Hermitian `Htrue` to `εK` on the electron
  sector, the decoded energy is within `σ + Λ σ² / (2 λ_eff²) + εK` of a sector eigenvalue of `Htrue`.
* Numeric instances at the deposit's `Λ`, `g` (Hartree): the formula reproduces the baseline call counts at
  `σ = 1 mHa` (68,572 and 33,564), and at `σ = 1.2 mHa` gives 57,143 and 27,970 calls; with Fu and Shang's per-call
  Toffoli counts (13,129 and 9,143, computed, not proved here) the totals are 750,230,447 and 255,729,710, below
  B = 900,281,788 and 285,663,420.

NOT in this file (listed as ASSUMED or computed in the claim): the SOS dilation giving `B` from `H - L = A†A`, the
per-call Toffoli counts, the CCSD(T) measurement of the factorization error (the baseline's proxy, not a bound),
and the success probability or RMS error of a particular phase-estimation circuit (`σ` here is a worst-case
resolution given a phase estimate within `π / (2 S)`, as in `QC14.CoreEnergy.qpe_energy_error`).
-/

@[expose] public section

namespace QC14.CoreSA

open QuantumComputation QuantumComputation.Specs Matrix Operator
open QC14.CoreWalk QC14.CoreEnergy
open scoped Matrix Real

variable {k m : ℕ}

/-- `λ_eff = sqrt(g (2Λ - g))`, the slope of `L + Λ (1 + cos φ)` at `E - L = g`. -/
noncomputable def lamEff (Λ g : ℝ) : ℝ := Real.sqrt (g * (2 * Λ - g))

/-- Spectrum-amplified call count `⌈π λ_eff / (2 σ)⌉`. -/
noncomputable def saCalls (Λ g σ : ℝ) : ℕ := qpeWalkSteps (lamEff Λ g) σ

/-- `W²` eigenphases: an eigenvector of `B` with eigenvalue `b`, `b² = E - L`, `α² = 2Λ`, gives a nonzero
`v` with `W² v = exp(i s arccos((E - L)/Λ - 1)) v` for some `s = ±1`. -/
theorem sa_walk_sq_eigen {α Λ L E b : ℝ} {B : Operator (2 ^ k)} {U : Unitary (2 ^ (k + m))}
    (hU : IsQubitizedBlockEncodingUnitary α B U) (x : Fin (2 ^ (k + m)) → ℂ)
    (hPx : walkAuxZeroProjector k m *ᵥ x = x) (hBx : sysEmbed k m B *ᵥ x = (b : ℂ) • x)
    (hx : x ≠ 0) (hlt : |b / α| < 1) (hΛ : 0 < Λ) (hα2 : α ^ 2 = 2 * Λ) (hb2 : b ^ 2 = E - L) :
    ∃ (v : Fin (2 ^ (k + m)) → ℂ) (s : ℝ), (s = 1 ∨ s = -1) ∧ v ≠ 0 ∧
      ((walkOperator U).1 * (walkOperator U).1) *ᵥ v =
        Complex.exp (((s * Real.arccos ((E - L) / Λ - 1) : ℝ) : ℂ) * Complex.I) • v := by
  sorry

/-- Decoder resolution: a phase estimate within `π / (2 S)`, `S = saCalls Λ g σ`, of an eigenphase
`± arccos((E - L)/Λ - 1)` with `0 < E - L ≤ g ≤ Λ` decodes to `L + Λ (1 + cos φest)` within
`σ + Λ σ² / (2 λ_eff²)` of `E`. -/
theorem sa_energy_error {Λ g σ L E φest s : ℝ} (hσ : 0 < σ) (hEL : 0 < E - L) (hg : E - L ≤ g)
    (hgΛ : g ≤ Λ) (hs : s = 1 ∨ s = -1)
    (h : |φest - s * Real.arccos ((E - L) / Λ - 1)| ≤ π / (2 * (saCalls Λ g σ : ℝ))) :
    |(L + Λ * (1 + Real.cos φest)) - E| ≤ σ + Λ * σ ^ 2 / (2 * lamEff Λ g ^ 2) := by
  sorry

/-- Budget composition: for a sector eigenvector of the implemented Hamiltonian `K` with eigenvalue `E`, and a
Hermitian `Htrue` agreeing with `K` to `εK` on the `η`-electron sector, the decoded energy is within
`σ + Λ σ² / (2 λ_eff²) + εK` of a sector eigenvalue of `Htrue`. -/
theorem sa_energy_budget {N η : ℕ} {K Htrue : Operator (2 ^ (2 * N))} {εK Λ g σ L E φest s : ℝ}
    (hH : Htrue.IsHermitian) (hAgree : AgreesOnElectronSector N η Htrue K εK)
    {ψ : Fin (2 ^ (2 * N)) → ℂ} (hψ : ψ ≠ 0)
    (hPψ : electronSectorProjector (2 * N) η *ᵥ ψ = ψ) (hKψ : K *ᵥ ψ = (E : ℂ) • ψ)
    (hσ : 0 < σ) (hEL : 0 < E - L) (hg : E - L ≤ g) (hgΛ : g ≤ Λ) (hs : s = 1 ∨ s = -1)
    (h : |φest - s * Real.arccos ((E - L) / Λ - 1)| ≤ π / (2 * (saCalls Λ g σ : ℝ))) :
    ∃ (φ : Fin (2 ^ (2 * N)) → ℂ) (E' : ℝ), φ ≠ 0 ∧
      electronSectorProjector (2 * N) η *ᵥ φ = φ ∧ Htrue *ᵥ φ = (E' : ℂ) • φ ∧
      |(L + Λ * (1 + Real.cos φest)) - E'| ≤ σ + Λ * σ ^ 2 / (2 * lamEff Λ g ^ 2) + εK := by
  sorry

/-! Numeric instances. `Λ` and `g` are the deposit's values (Zenodo 17066718, final_rbc_systems.csv columns
"Spectral norm above zero" and "Adjusted SOS Gap"), in Hartree; `σ` in Hartree. -/

/-- Li et al. space (113e, 76o): the formula reproduces the baseline's 68,572 calls at `σ = 1 mHa`. -/
theorem li_calls_baseline : saCalls 179.72964 5.382034968 0.001 = 68572 := by
  sorry

/-- Reiher et al. space (54e, 54o): the formula reproduces the baseline's 33,564 calls at `σ = 1 mHa`. -/
theorem reiher_calls_baseline : saCalls 58.344006 4.05352563 0.001 = 33564 := by
  sorry

/-- Li: 57,143 calls at `σ = 1.2 mHa`; with 13,129 Toffolis per call, 750,230,447 < 900,281,788. -/
theorem li_calls_below : saCalls 179.72964 5.382034968 0.0012 = 57143 ∧
    saCalls 179.72964 5.382034968 0.0012 * 13129 = 750230447 ∧ 750230447 < 900281788 := by
  sorry

/-- Reiher: 27,970 calls at `σ = 1.2 mHa`; with 9,143 Toffolis per call, 255,729,710 < 285,663,420. -/
theorem reiher_calls_below : saCalls 58.344006 4.05352563 0.0012 = 27970 ∧
    saCalls 58.344006 4.05352563 0.0012 * 9143 = 255729710 ∧ 255729710 < 285663420 := by
  sorry

/-- The curvature term at `σ = 1.2 mHa` is below `1e-7` Ha (1e-4 mHa) at both pins, and `g ≤ Λ` holds. -/
theorem second_order_small :
    (5.382034968 : ℝ) ≤ 179.72964 ∧ (4.05352563 : ℝ) ≤ 58.344006 ∧
    (179.72964 : ℝ) * 0.0012 ^ 2 / (2 * lamEff 179.72964 5.382034968 ^ 2) < 1e-7 ∧
    (58.344006 : ℝ) * 0.0012 ^ 2 / (2 * lamEff 58.344006 4.05352563 ^ 2) < 1e-7 := by
  sorry

end QC14.CoreSA
