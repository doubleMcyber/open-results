module

public import THC.E8Li

/-!
# Route A unit U3: the E8 hook

DeepMind's chain (a88de8f, `Solution/DihedralWalkQPE46687.lean:5727`) consumes the variational
hypothesis `P450RefVarBound eRef`, hard-coded to `thcHamiltonian P450.dfthc` with 63 electrons in
58 orbitals. `LiRefVarBound` is the same predicate at `thcHamiltonian liDfthc`, 113 electrons in 76
orbitals. E8 (`QC14.E8.LiInst.li_refVarBound`) bounds `thcHamiltonian liDfthc + liEcore`; shifting
`T` by `liEcore` gives the predicate at `eRef = liEUpper - liEcore`, about `-208.719161` Ha, and by
monotonicity at the decimal `-208.7191`, the form DeepMind's `linarith`/`decide` steps consume.
-/

@[expose] public section

namespace QC14.RouteA

open Matrix QuantumComputation.Specs QC14.E8.LiSpec QC14.E8.LiInst
open scoped Matrix

/-- Variational upper-bound hypothesis `E₀(113e) ≤ eRef` on `thcHamiltonian liDfthc`; DeepMind's
`P450RefVarBound` with `P450.dfthc, 2 * 58, 63` replaced by `liDfthc, 2 * 76, 113`. -/
noncomputable abbrev LiRefVarBound (eRef : ℝ) : Prop :=
  ∀ (T : ℝ), (∀ (E' : ℝ) (φ : Fin (2 ^ (2 * 76)) → ℂ),
    (thcHamiltonian liDfthc *ᵥ φ = (E' : ℂ) • φ ∧
      electronSectorProjector (2 * 76) 113 *ᵥ φ = φ ∧ φ ≠ 0) → T ≤ E' + 0.1) → T ≤ eRef + 0.1

/-- The hypothesis is monotone in `eRef`. -/
theorem LiRefVarBound.mono {e e' : ℝ} (h : LiRefVarBound e) (hle : e ≤ e') : LiRefVarBound e' :=
  fun T hT => (h T hT).trans (by linarith)

/-- E8 in DeepMind's form, at `eRef = liEUpper - liEcore`. -/
theorem li_refVarBound_e8 : LiRefVarBound (liEUpper - liEcore) := by
  intro T hT
  have h := li_refVarBound 0.1 (T + liEcore) (fun E' φ hφ => by
    have := hT E' φ hφ
    linarith)
  linarith

/-- The constant offset of the frozen rounded Li operator as an explicit rational. -/
theorem liEcoreQ_eq :
    liEcoreQ = -61412226287842896012317369181 / 2800224973761146790084608 := by
  decide +kernel

/-- `liEUpper - liEcore ≤ -208.7191` (the exact value is about `-208.719161169`). -/
theorem liERef_le : liEUpper - liEcore ≤ -208.7191 := by
  have h : (liEUpperQ - liEcoreQ : ℚ) ≤ -2087191 / 10000 := by
    rw [liEcoreQ_eq]; norm_num [liEUpperQ]
  have h' : ((liEUpperQ - liEcoreQ : ℚ) : ℝ) ≤ ((-2087191 / 10000 : ℚ) : ℝ) := by exact_mod_cast h
  simp only [liEUpper, liEcore]
  push_cast at h'
  linarith

/-- E8 in DeepMind's form at the decimal `eRef = -208.7191`. -/
theorem li_refVarBound_dec : LiRefVarBound (-208.7191) :=
  li_refVarBound_e8.mono liERef_le

end QC14.RouteA
